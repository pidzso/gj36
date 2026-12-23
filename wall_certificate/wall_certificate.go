// wall_certificate: exact certificate for symmetric Venn diagrams of five congruent a-by-1 rectangles.
//
// Establishes: Theorems B and C (mode full: every cell of the arrangement of the 160 walls and the
// planes X = 0, Y = 0, a = 1, a = 16 in Delta_16, 4242 vertices, 14510 edges, 16083 two-dimensional
// and 5814 three-dimensional cells, Euler characteristic 1; exactly 16 vertices and 16 edges are Venn
// diagrams, all on the line L_F with a > a0; every vertex off a = 16 has a < 14.22), and Theorem A by
// the second program of Section 7 (mode slice: the plane a = 1 over the quadrant 0 <= X, Y <= 1/2,
// 672 vertices, 1416 edges, 745 faces, no Venn diagram). In mode slice the output file lists every cell with its
// sign data, faces, distinct labels and Venn decision; in mode full it lists the Venn cells, the
// counts, and every vertex and edge; vertices carry exact coordinates for check_cells_geometric.py.
//
// Build and run in this folder: go build, then
//   wall_certificate full  A out.txt   enumerate every cell of the wall arrangement in the domain
//                                      0<=X<=a/2, 0<=Y<=1/2, 1<=a<=A, decide Venn at each by its sign vector
//   wall_certificate slice out.txt     the same restricted to the plane a = 1 (squares)
//   wall_certificate pts file          combinatorial Venn test at the dyadic points of file
// Run time on a laptop core: full 16 under 1 min; slice a few seconds.
//
// Field: K = Q(t), t = 2 sin 72 deg, t^4 = 5 t^2 - 5 (t is an algebraic integer).  All wall
// coefficients lie in Z[t]; points are kept in homogeneous form (num in Z[t]^3, w in Z[t], w > 0),
// so every quantity is an element of Z[t] with int64 coefficients (overflow is checked and aborts).
// Signs: exact zero test (coefficients), otherwise float64 evaluation with an error bound, and a
// 600-bit big.Float evaluation when the float bound does not decide. The bound: the float64 error is
// below 1.6e-15 sum |q_i t^i|, and a non-zero element of Z[t] has absolute value at least M^-3 when M
// bounds the absolute values of its four conjugates (Section 7 of the paper).
package main

import (
	"bufio"
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"os"
	"sort"
	"strconv"
	"strings"
)

// ---------------- Z[t] ----------------
type Zt [4]int64

func abs64(a int64) uint64 {
	if a < 0 {
		return uint64(-a)
	}
	return uint64(a)
}
func cadd(a, b int64) int64 {
	s := a + b
	if (a > 0 && b > 0 && s < 0) || (a < 0 && b < 0 && s >= 0) {
		panic("overflow add")
	}
	return s
}
func cmul(a, b int64) int64 {
	if a == 0 || b == 0 {
		return 0
	}
	hi, lo := bits.Mul64(abs64(a), abs64(b))
	if hi != 0 || lo > math.MaxInt64>>1 {
		panic("overflow mul")
	}
	p := int64(lo)
	if (a < 0) != (b < 0) {
		p = -p
	}
	return p
}
func zadd(a, b Zt) Zt { return Zt{cadd(a[0], b[0]), cadd(a[1], b[1]), cadd(a[2], b[2]), cadd(a[3], b[3])} }
func zneg(a Zt) Zt  { return Zt{-a[0], -a[1], -a[2], -a[3]} }
func zsub(a, b Zt) Zt { return zadd(a, zneg(b)) }
func zint(q int64) Zt { return Zt{q, 0, 0, 0} }
func zscal(q int64, a Zt) Zt {
	return Zt{cmul(q, a[0]), cmul(q, a[1]), cmul(q, a[2]), cmul(q, a[3])}
}
func zmul(a, b Zt) Zt {
	var c [7]int64
	for i := 0; i < 4; i++ {
		if a[i] == 0 {
			continue
		}
		for j := 0; j < 4; j++ {
			c[i+j] = cadd(c[i+j], cmul(a[i], b[j]))
		}
	}
	for d := 6; d >= 4; d-- { // t^d = 5 t^(d-2) - 5 t^(d-4)
		v := c[d]
		c[d] = 0
		c[d-2] = cadd(c[d-2], cmul(5, v))
		c[d-4] = cadd(c[d-4], cmul(-5, v))
	}
	return Zt{c[0], c[1], c[2], c[3]}
}
func ziszero(a Zt) bool { return a[0] == 0 && a[1] == 0 && a[2] == 0 && a[3] == 0 }

var tf [4]float64
var tb [4]*big.Float
var nBig int

func initT() {
	t := math.Sqrt((5 + math.Sqrt(5)) / 2)
	tf = [4]float64{1, t, t * t, t * t * t}
	prec := uint(600)
	five := new(big.Float).SetPrec(prec).SetInt64(5)
	r5 := new(big.Float).SetPrec(prec).Sqrt(five)
	x := new(big.Float).SetPrec(prec).Add(five, r5)
	x.Quo(x, new(big.Float).SetPrec(prec).SetInt64(2))
	tt := new(big.Float).SetPrec(prec).Sqrt(x)
	tb[0] = new(big.Float).SetPrec(prec).SetInt64(1)
	for i := 1; i < 4; i++ {
		tb[i] = new(big.Float).SetPrec(prec).Mul(tb[i-1], tt)
	}
	// check t^4 = 5t^2 - 5 at high precision
	c := new(big.Float).SetPrec(prec).Mul(tb[2], tb[2])
	d := new(big.Float).SetPrec(prec).Mul(five, tb[2])
	d.Sub(d, five)
	c.Sub(c, d)
	if c.Abs(c).Cmp(new(big.Float).SetFloat64(1e-150)) > 0 {
		panic("t check")
	}
}

func zsign(a Zt) int {
	if ziszero(a) {
		return 0
	}
	v, B := 0.0, 0.0
	for i := 0; i < 4; i++ {
		x := float64(a[i]) * tf[i]
		v += x
		B += math.Abs(x)
	}
	B = B*1e-14 + 1e-300
	if v > B {
		return 1
	}
	if v < -B {
		return -1
	}
	nBig++
	s := new(big.Float).SetPrec(600)
	for i := 0; i < 4; i++ {
		x := new(big.Float).SetPrec(600).SetInt64(a[i])
		x.Mul(x, tb[i])
		s.Add(s, x)
	}
	// nonzero elements of Z[t] with |coeffs| < 2^62 have |value| > 2^-300 (Section 7 of the paper)
	if s.Sign() == 0 || new(big.Float).Abs(s).Cmp(new(big.Float).SetMantExp(big.NewFloat(1), -300)) < 0 {
		panic("undecided sign")
	}
	return s.Sign()
}
func zfloat(a Zt) float64 {
	v := 0.0
	for i := 0; i < 4; i++ {
		v += float64(a[i]) * tf[i]
	}
	return v
}

type V4 [4]Zt // plane coefficients (X, Y, a, 1) or homogeneous point (X, Y, a, w)

func gcd64(a, b int64) int64 {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	return a
}
func normalize(v V4) V4 {
	g := int64(0)
	for _, z := range v {
		for _, x := range z {
			g = gcd64(g, x)
		}
	}
	if g > 1 {
		for i := range v {
			for j := range v[i] {
				v[i][j] /= g
			}
		}
	}
	return v
}
func parallel(u, v V4) (bool, int) {
	for a := 0; a < 4; a++ {
		for b := a + 1; b < 4; b++ {
			if !ziszero(zsub(zmul(u[a], v[b]), zmul(u[b], v[a]))) {
				return false, 0
			}
		}
	}
	for m := 0; m < 4; m++ {
		if !ziszero(u[m]) {
			return true, zsign(u[m]) * zsign(v[m])
		}
	}
	return false, 0
}

// ---------------- geometry of the 20 edge lines ----------------
// line l = 4k+e; scaled normal N = 2 n; scaled offset 2h = coefficients of (X, Y, a, 1)
var C2, S2 [5]Zt // 2 cos 72k, 2 sin 72k

func lineN(l int) [2]Zt {
	k, e := l/4, l%4
	c, s := C2[k], S2[k]
	if e%2 == 0 {
		return [2]Zt{c, s}
	}
	return [2]Zt{zneg(s), c}
}

var H2 = [4][4]int64{{2, 0, 1, 0}, {0, 2, 0, 1}, {2, 0, -1, 0}, {0, 2, 0, -1}}

func cross2(u, v [2]Zt) Zt { return zsub(zmul(u[0], v[1]), zmul(u[1], v[0])) }

// D'' = 8 D for the ordered triple (rows (n, h))
func tripleD(i, j, k int) V4 {
	ni, nj, nk := lineN(i), lineN(j), lineN(k)
	ws := [3]Zt{cross2(nj, nk), cross2(nk, ni), cross2(ni, nj)}
	ls := [3]int{i, j, k}
	var out V4
	for q := 0; q < 3; q++ {
		h := H2[ls[q]%4]
		for c := 0; c < 4; c++ {
			if h[c] != 0 {
				out[c] = zadd(out[c], zscal(h[c], ws[q]))
			}
		}
	}
	return out
}

func ang(l int) int { return 4*(l/4) + 5*((l%4)%2) } // angle of n_l in units of 18 degrees
func crossSign(i, j int) int {                       // sign of n_i x n_j
	d := ((ang(j)-ang(i))%20 + 20) % 20
	if d == 0 || d == 10 {
		return 0
	}
	if d < 10 {
		return 1
	}
	return -1
}
func segSig(l int) int {
	if l%4 < 2 {
		return 1
	}
	return -1
}
func segAng(l int) int { // direction of travel along segment l, units of 18 degrees
	a := ang(l) + 5
	if segSig(l) < 0 {
		a += 10
	}
	return a % 20
}
func req(l int) int {
	if l%4 < 2 {
		return -1
	}
	return 1
}

// ---------------- planes ----------------
type Plane struct {
	c    V4
	name string
}

var planes []Plane
var tripPl [20][20][20]int16 // plane index or -1
var tripMu [20][20][20]int8  // multiplier sign (or the constant sign when tripPl = -1)

func addPlane(c V4, name string) (int, int) {
	for i, p := range planes {
		if ok, mu := parallel(p.c, c); ok {
			if !strings.Contains(planes[i].name, name) {
				planes[i].name += "=" + name
			}
			return i, mu
		}
	}
	planes = append(planes, Plane{normalize(c), name})
	return len(planes) - 1, 1
}

func buildWalls() {
	for i := 0; i < 20; i++ {
		for j := 0; j < 20; j++ {
			for k := 0; k < 20; k++ {
				tripPl[i][j][k] = -2
			}
		}
	}
	for i := 0; i < 20; i++ {
		for j := i + 1; j < 20; j++ {
			for k := j + 1; k < 20; k++ {
				D := tripleD(i, j, k)
				par := crossSign(i, j) == 0 || crossSign(i, k) == 0 || crossSign(j, k) == 0
				pl, mu := -1, 0
				if ziszero(D[0]) && ziszero(D[1]) && ziszero(D[2]) {
					mu = zsign(D[3])
					if mu == 0 {
						panic("zero D")
					}
				} else if ziszero(D[0]) && ziszero(D[1]) && ziszero(D[3]) {
					mu = zsign(D[2]) // multiple of a, a > 0
				} else {
					if par {
						panic("parallel pair with a genuine plane")
					}
					rs := []int{i / 4, j / 4, k / 4}
					kind := "T"
					if rs[0] == rs[1] || rs[1] == rs[2] || rs[0] == rs[2] {
						kind = "C"
					}
					pl, mu = addPlane(D, fmt.Sprintf("%s%d-%d-%d", kind, i, j, k))
				}
				perm := [][3]int{{i, j, k}, {j, k, i}, {k, i, j}, {j, i, k}, {i, k, j}, {k, j, i}}
				for q, p := range perm {
					s := 1
					if q >= 3 {
						s = -1
					}
					tripPl[p[0]][p[1]][p[2]] = int16(pl)
					tripMu[p[0]][p[1]][p[2]] = int8(s * mu)
				}
			}
		}
	}
}

// ---------------- combinatorial Venn test from a sign vector ----------------
type VennRes struct {
	venn, conn         bool
	nfaces             int
	cnt                [32]int
	triple, quad, dbl  int
}

func venn(sig []int8) VennRes {
	dsign := func(i, j, k int) int {
		p := tripPl[i][j][k]
		if p == -2 {
			panic("triple")
		}
		if p < 0 {
			return int(tripMu[i][j][k])
		}
		return int(tripMu[i][j][k]) * int(sig[p])
	}
	// cmp(i,j,k) = sign(lambda_ij - lambda_ik) on line i
	cmp := func(i, j, k int) int {
		if j == k {
			return 0
		}
		return -dsign(i, j, k) * crossSign(i, j) * crossSign(i, k)
	}
	prev := func(i int) int { return 4*(i/4) + (i%4+3)%4 }
	next := func(i int) int { return 4*(i/4) + (i%4+1)%4 }
	onSeg := func(i, j int) bool {
		if j == prev(i) || j == next(i) {
			return true
		}
		s := segSig(i)
		return s*cmp(i, j, prev(i)) >= 0 && s*cmp(i, j, next(i)) <= 0
	}
	// real points: pairs {i,j}
	id := func(i, j int) int {
		if i > j {
			i, j = j, i
		}
		return i*20 + j
	}
	real := make([]bool, 400)
	for i := 0; i < 20; i++ {
		for j := i + 1; j < 20; j++ {
			if crossSign(i, j) == 0 {
				continue
			}
			if i/4 == j/4 {
				real[id(i, j)] = true // corner (adjacent edges)
			} else if onSeg(i, j) && onSeg(j, i) {
				real[id(i, j)] = true
			}
		}
	}
	par := make([]int, 400)
	for i := range par {
		par[i] = i
	}
	var find func(int) int
	find = func(x int) int {
		for par[x] != x {
			par[x] = par[par[x]]
			x = par[x]
		}
		return x
	}
	onLine := make([][]int, 20) // other line index x with {i,x} real
	for i := 0; i < 20; i++ {
		for x := 0; x < 20; x++ {
			if x != i && crossSign(i, x) != 0 && real[id(i, x)] {
				onLine[i] = append(onLine[i], x)
			}
		}
		for a := 0; a < len(onLine[i]); a++ {
			for b := a + 1; b < len(onLine[i]); b++ {
				if cmp(i, onLine[i][a], onLine[i][b]) == 0 {
					par[find(id(i, onLine[i][a]))] = find(id(i, onLine[i][b]))
				}
			}
		}
	}
	type HE struct {
		u, v, line, dir int
	}
	out := map[int][]HE{}
	repOn := map[[2]int]int{} // (class, line) -> representative other line
	for i := 0; i < 20; i++ {
		L := append([]int(nil), onLine[i]...)
		s := segSig(i)
		sort.SliceStable(L, func(a, b int) bool { return s*cmp(i, L[a], L[b]) < 0 })
		seq := []int{}
		for q, x := range L {
			c := find(id(i, x))
			repOn[[2]int{c, i}] = x
			if q > 0 {
				d := s * cmp(i, L[q-1], x)
				if d > 0 {
					panic("order")
				}
				if d == 0 {
					if find(id(i, L[q-1])) != c {
						panic("class")
					}
					continue
				}
			}
			seq = append(seq, c)
		}
		// endpoints of the segment must be the first and last points
		if find(id(i, L[0])) != find(id(i, prev(i))) || find(id(i, L[len(L)-1])) != find(id(i, next(i))) {
			panic("segment ends")
		}
		for q := 0; q+1 < len(seq); q++ {
			u, v := seq[q], seq[q+1]
			if u == v {
				panic("repeat")
			}
			out[u] = append(out[u], HE{u, v, i, 1})
			out[v] = append(out[v], HE{v, u, i, -1})
		}
	}
	angOf := func(h HE) int {
		a := segAng(h.line)
		if h.dir < 0 {
			a = (a + 10) % 20
		}
		return a
	}
	for u := range out {
		hs := out[u]
		sort.Slice(hs, func(a, b int) bool { return angOf(hs[a]) < angOf(hs[b]) })
		for q := 1; q < len(hs); q++ {
			if angOf(hs[q]) == angOf(hs[q-1]) {
				panic("same direction")
			}
		}
		out[u] = hs
	}
	var res VennRes
	// multiplicities
	for u, hs := range out {
		_ = u
		ls := map[int]bool{}
		for _, h := range hs {
			ls[h.line/4] = true
		}
		switch len(ls) {
		case 2:
			res.dbl++
		case 3:
			res.triple++
		case 4, 5:
			res.quad++
		}
	}
	seen := map[HE]bool{}
	for _, hs := range out {
		for _, h0 := range hs {
			if seen[h0] {
				continue
			}
			cur := h0
			for !seen[cur] {
				seen[cur] = true
				hv := out[cur.v]
				rev := HE{cur.v, cur.u, cur.line, -cur.dir}
				j := -1
				for q, h := range hv {
					if h == rev {
						j = q
					}
				}
				if j < 0 {
					panic("rev")
				}
				cur = hv[(j-1+len(hv))%len(hv)]
			}
			// membership of the face left of h0, just after its start point
			i := h0.line
			mask := 0
			if h0.dir == 1 {
				mask |= 1 << (i / 4)
			}
			x := repOn[[2]int{h0.u, i}]
			tau := segSig(i) * h0.dir
			for q := 0; q < 5; q++ {
				if q == i/4 {
					continue
				}
				in := true
				for e := 0; e < 4; e++ {
					j := 4*q + e
					s := 0
					if x != j {
						s = cmp(i, x, j)
					}
					if s == 0 {
						s = tau
					}
					if s*crossSign(i, j) != req(j) {
						in = false
						break
					}
				}
				if in {
					mask |= 1 << q
				}
			}
			res.cnt[mask]++
			res.nfaces++
		}
	}
	// connectivity of the union of the curves
	cp := map[int]int{}
	var f2 func(int) int
	f2 = func(x int) int {
		if _, ok := cp[x]; !ok {
			cp[x] = x
		}
		for cp[x] != x {
			x = cp[x]
		}
		return x
	}
	for u, hs := range out {
		for _, h := range hs {
			cp[f2(u)] = f2(h.v)
		}
	}
	roots := map[int]bool{}
	for u := range out {
		roots[f2(u)] = true
	}
	res.conn = len(roots) == 1
	nd := 0
	for _, c := range res.cnt {
		if c > 0 {
			nd++
		}
	}
	res.venn = res.conn && res.nfaces == 32 && nd == 32
	return res
}

// ---------------- points and signs ----------------
func evalPlane(p V4, x V4) Zt {
	s := zmul(p[3], x[3])
	for m := 0; m < 3; m++ {
		s = zadd(s, zmul(p[m], x[m]))
	}
	return s
}
func signVec(x V4) []int8 {
	sg := make([]int8, len(planes))
	for k, p := range planes {
		sg[k] = int8(zsign(evalPlane(p.c, x)))
	}
	return sg
}
func det3(m [3][3]Zt) Zt {
	t1 := zmul(m[0][0], zsub(zmul(m[1][1], m[2][2]), zmul(m[1][2], m[2][1])))
	t2 := zmul(m[0][1], zsub(zmul(m[1][0], m[2][2]), zmul(m[1][2], m[2][0])))
	t3 := zmul(m[0][2], zsub(zmul(m[1][0], m[2][1]), zmul(m[1][1], m[2][0])))
	return zadd(zsub(t1, t2), t3)
}
func cross3(u, v [3]Zt) [3]Zt {
	return [3]Zt{zsub(zmul(u[1], v[2]), zmul(u[2], v[1])), zsub(zmul(u[2], v[0]), zmul(u[0], v[2])), zsub(zmul(u[0], v[1]), zmul(u[1], v[0]))}
}
func dot3(u, v [3]Zt) Zt { return zadd(zadd(zmul(u[0], v[0]), zmul(u[1], v[1])), zmul(u[2], v[2])) }
func nrm(p Plane) [3]Zt { return [3]Zt{p.c[0], p.c[1], p.c[2]} }

func pointFloat(x V4) [3]float64 {
	w := zfloat(x[3])
	return [3]float64{zfloat(x[0]) / w, zfloat(x[1]) / w, zfloat(x[2]) / w}
}

// box functions: plane index and orientation, inside <=> mu*f >= 0
type Box struct {
	pl, mu int
	name   string
}

var boxes []Box

func main() {
	initT()
	C2 = [5]Zt{{2, 0, 0, 0}, {-3, 0, 1, 0}, {2, 0, -1, 0}, {2, 0, -1, 0}, {-3, 0, 1, 0}}
	S2 = [5]Zt{{0, 0, 0, 0}, {0, 1, 0, 0}, {0, -3, 0, 1}, {0, 3, 0, -1}, {0, -1, 0, 0}}
	for k := 0; k < 5; k++ { // (2cos)^2 + (2sin)^2 = 4 and float check
		if zmul(C2[k], C2[k]) != zsub(zint(4), zmul(S2[k], S2[k])) {
			panic("trig")
		}
		if math.Abs(zfloat(C2[k])-2*math.Cos(2*math.Pi*float64(k)/5)) > 1e-12 || math.Abs(zfloat(S2[k])-2*math.Sin(2*math.Pi*float64(k)/5)) > 1e-12 {
			panic("trig float")
		}
	}
	buildWalls()
	nWalls := len(planes)
	mode := os.Args[1]
	A := int64(16)
	if mode == "full" {
		v, _ := strconv.Atoi(os.Args[2])
		A = int64(v)
	}
	addBox := func(c V4, name string) {
		pl, mu := addPlane(c, name)
		boxes = append(boxes, Box{pl, mu, name})
	}
	addBox(V4{zint(1), {}, {}, {}}, "X>=0")
	addBox(V4{{}, zint(1), {}, {}}, "Y>=0")
	addBox(V4{{}, {}, zint(1), zint(-1)}, "a>=1")
	addBox(V4{{}, {}, zint(-1), zint(A)}, "a<=A")
	addBox(V4{zint(-2), {}, zint(1), {}}, "X<=a/2")
	addBox(V4{{}, zint(-2), {}, zint(1)}, "Y<=1/2")
	NP := len(planes)
	fmt.Printf("walls %d, planes with box %d, triple-sign evaluations needing 600-bit floats so far %d\n", nWalls, NP, nBig)
	for _, b := range boxes {
		fmt.Printf("  box %s -> plane %d (%s) mu %d\n", b.name, b.pl, planes[b.pl].name, b.mu)
	}
	idxA := boxes[3].pl
	idxA1 := boxes[2].pl

	if mode == "pts" {
		f, _ := os.Open(os.Args[2])
		sc := bufio.NewScanner(f)
		for sc.Scan() {
			fs := strings.Fields(sc.Text())
			var x V4
			for m := 0; m < 3; m++ {
				fv, _ := strconv.ParseFloat(fs[m], 64)
				r := new(big.Rat).SetFloat64(fv)
				r.Mul(r, big.NewRat(1<<30, 1))
				if !r.IsInt() {
					panic("not dyadic")
				}
				x[m] = zint(r.Num().Int64())
			}
			x[3] = zint(1 << 30)
			r := venn(signVec(x))
			nd := 0
			for _, c := range r.cnt {
				if c > 0 {
					nd++
				}
			}
			fmt.Println(r.nfaces, nd, r.venn)
		}
		return
	}
	of, _ := os.Create(os.Args[len(os.Args)-1])
	W := bufio.NewWriter(of)
	defer of.Close()
	defer W.Flush()
	for i, p := range planes {
		fmt.Fprintf(W, "PLANE %d %s %v\n", i, p.name, p.c)
	}
	inBox := func(sg []int8, bounded bool) bool {
		for q, b := range boxes {
			if q == 3 && !bounded {
				continue
			}
			if int(sg[b.pl])*b.mu < 0 {
				return false
			}
		}
		return true
	}
	slice := mode == "slice"
	// ---- vertices ----
	type Vtx struct {
		x  V4
		sg []int8
	}
	verts := []Vtx{}
	vkey := map[string]int{}
	maxA := -1.0
	for p := 0; p < NP; p++ {
		for q := p + 1; q < NP; q++ {
			for r := q + 1; r < NP; r++ {
				if slice && p != idxA1 && q != idxA1 && r != idxA1 {
					continue
				}
				m := [3][3]Zt{{planes[p].c[0], planes[p].c[1], planes[p].c[2]}, {planes[q].c[0], planes[q].c[1], planes[q].c[2]}, {planes[r].c[0], planes[r].c[1], planes[r].c[2]}}
				w := det3(m)
				if ziszero(w) {
					continue
				}
				b := [3]Zt{zneg(planes[p].c[3]), zneg(planes[q].c[3]), zneg(planes[r].c[3])}
				var x V4
				for c := 0; c < 3; c++ {
					mc := m
					for rr := 0; rr < 3; rr++ {
						mc[rr][c] = b[rr]
					}
					x[c] = det3(mc)
				}
				x[3] = w
				if zsign(w) < 0 {
					for c := 0; c < 4; c++ {
						x[c] = zneg(x[c])
					}
				}
				x = normalize(x)
				// quick box test before the full sign vector
				ok := true
				hasA := p == idxA || q == idxA || r == idxA
				for qq, bx := range boxes {
					if qq == 3 && !hasA {
						continue
					}
					if int(zsign(evalPlane(planes[bx.pl].c, x)))*bx.mu < 0 {
						ok = false
						break
					}
				}
				if !ok {
					continue
				}
				if !hasA {
					// vertex of the arrangement without the plane a = A: must satisfy a < A
					if s := zsign(evalPlane(planes[idxA].c, x)) * boxes[3].mu; s <= 0 {
						panic(fmt.Sprintf("vertex with a >= A: %v", pointFloat(x)))
					}
					if fa := pointFloat(x)[2]; fa > maxA {
						maxA = fa
					}
				}
				sg := signVec(x)
				k := string(int8sToBytes(sg))
				if _, ok := vkey[k]; !ok {
					vkey[k] = len(verts)
					verts = append(verts, Vtx{x, sg})
				}
			}
		}
	}
	fmt.Printf("vertices %d (max a over vertices off the plane a=A: %.6f < A=%d)\n", len(verts), maxA, A)
	// ---- lines and 1-cells ----
	pairV := map[[2]int][]int{}
	for vi, v := range verts {
		z := []int{}
		for k, s := range v.sg {
			if s == 0 {
				z = append(z, k)
			}
		}
		for a := 0; a < len(z); a++ {
			for b := a + 1; b < len(z); b++ {
				pairV[[2]int{z[a], z[b]}] = append(pairV[[2]int{z[a], z[b]}], vi)
			}
		}
	}
	cells := []map[string]bool{{}, {}, {}, {}}
	e1list := [][3]int{}
	e1sig := [][]int8{}
	for _, v := range verts {
		cells[0][string(int8sToBytes(v.sg))] = true
	}
	nLines := 0
	keys := make([][2]int, 0, len(pairV))
	for k := range pairV {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(a, b int) bool {
		if keys[a][0] != keys[b][0] {
			return keys[a][0] < keys[b][0]
		}
		return keys[a][1] < keys[b][1]
	})
	for _, key := range keys {
		vs := pairV[key]
		if len(vs) < 2 {
			continue
		}
		pi, pj := key[0], key[1]
		dir := cross3(nrm(planes[pi]), nrm(planes[pj]))
		if ziszero(dir[0]) && ziszero(dir[1]) && ziszero(dir[2]) {
			continue
		}
		// S = planes vanishing at all vertices of the line
		S := []int{}
		for k := 0; k < NP; k++ {
			all := true
			for _, vi := range vs {
				if verts[vi].sg[k] != 0 {
					all = false
					break
				}
			}
			if all {
				S = append(S, k)
			}
		}
		if S[0] != pi || S[1] != pj {
			continue
		}
		if slice {
			in := false
			for _, k := range S {
				if k == idxA1 {
					in = true
				}
			}
			if !in {
				continue
			}
		}
		nLines++
		inS := map[int]bool{}
		for _, k := range S {
			inS[k] = true
		}
		pos := func(vi int) Zt { return dot3(dir, [3]Zt{verts[vi].x[0], verts[vi].x[1], verts[vi].x[2]}) }
		sort.Slice(vs, func(a, b int) bool {
			xa, xb := verts[vs[a]].x, verts[vs[b]].x
			return zsign(zsub(zmul(pos(vs[a]), xb[3]), zmul(pos(vs[b]), xa[3]))) < 0
		})
		for q := 0; q+1 < len(vs); q++ {
			v1, v2 := verts[vs[q]], verts[vs[q+1]]
			if zsign(zsub(zmul(pos(vs[q]), v2.x[3]), zmul(pos(vs[q+1]), v1.x[3]))) >= 0 {
				panic("vertex order")
			}
			sg := make([]int8, NP)
			for k := 0; k < NP; k++ {
				if inS[k] {
					continue
				}
				s1, s2 := v1.sg[k], v2.sg[k]
				if s1*s2 < 0 {
					panic("a plane crosses a 1-cell: missing vertex")
				}
				if s1 == 0 && s2 == 0 {
					panic("plane vanishing on two vertices but not in S")
				}
				if s1 != 0 {
					sg[k] = s1
				} else {
					sg[k] = s2
				}
			}
			cells[1][string(int8sToBytes(sg))] = true
			e1list = append(e1list, [3]int{vs[q], vs[q+1], 0})
			e1sig = append(e1sig, sg)
			// incident 2-cells and 3-cells
			for _, k := range S {
				rk := cross3(nrm(planes[k]), dir)
				for _, e1 := range []int8{1, -1} {
					s2c := append([]int8(nil), sg...)
					for _, l := range S {
						if l == k {
							continue
						}
						g := int8(zsign(dot3(nrm(planes[l]), rk)))
						if g == 0 {
							panic("g=0")
						}
						s2c[l] = e1 * g
					}
					if slice && k != idxA1 {
						continue
					}
					if inBox(s2c, true) {
						cells[2][string(int8sToBytes(s2c))] = true
					}
					if slice {
						continue
					}
					for _, e2 := range []int8{1, -1} {
						s3 := append([]int8(nil), s2c...)
						s3[k] = e2
						if inBox(s3, true) {
							cells[3][string(int8sToBytes(s3))] = true
						}
					}
				}
			}
		}
	}
	fmt.Printf("lines %d; cells by dimension: 0:%d 1:%d 2:%d 3:%d\n", nLines, len(cells[0]), len(cells[1]), len(cells[2]), len(cells[3]))
	// ---- checks: dimension by zero set, Euler characteristics ----
	chi := 0
	for d := 0; d < 4; d++ {
		for k := range cells[d] {
			z := 0
			for _, b := range []byte(k) {
				if int8(b) == 0 {
					z++
				}
			}
			_ = z
			if d%2 == 0 {
				chi++
			} else {
				chi--
			}
		}
	}
	if slice {
		chi = len(cells[0]) - len(cells[1]) + len(cells[2])
	}
	fmt.Printf("Euler characteristic of the domain from the cell counts: %d (must be 1)\n", chi)
	// per plane
	badPl := 0
	nonEmpty := 0
	for k := 0; k < NP; k++ {
		c := 0
		any := false
		for d := 0; d < 3; d++ {
			for key := range cells[d] {
				if int8(key[k]) == 0 {
					any = true
					if d%2 == 0 {
						c++
					} else {
						c--
					}
				}
			}
		}
		if any {
			nonEmpty++
			if c != 1 && !(slice && k != idxA1) {
				badPl++
				fmt.Printf("  plane %d %s chi %d\n", k, planes[k].name, c)
			}
		}
	}
	if slice {
		fmt.Printf("slice mode: per-line check skipped\n")
	} else {
		fmt.Printf("planes meeting the domain %d; planes whose cells have Euler characteristic != 1: %d\n", nonEmpty, badPl)
	}
	// dimension consistency: zero sets
	for d := 0; d < 4; d++ {
		for key := range cells[d] {
			zs := [][3]Zt{}
			for k := 0; k < NP; k++ {
				if int8(key[k]) == 0 {
					zs = append(zs, nrm(planes[k]))
				}
			}
			if rank3(zs) != 3-d {
				panic(fmt.Sprintf("zero-set rank does not match dimension %d", d))
			}
		}
	}
	fmt.Println("zero-set rank = codimension for every cell: ok")
	// ---- Venn decision on every cell ----
	famA, famB := planeOfTriple(1, 11, 15), planeOfTriple(2, 6, 19)
	pa0 := planeOfTriple(0, 13, 14)
	fmt.Printf("family planes %d %d (%s | %s), a0 plane %d (%s)\n", famA, famB, planes[famA].name, planes[famB].name, pa0, planes[pa0].name)
	nV := [4]int{}
	hist := map[string]int{}
	for d := 0; d < 4; d++ {
		ks := make([]string, 0, len(cells[d]))
		for k := range cells[d] {
			ks = append(ks, k)
		}
		sort.Strings(ks)
		for _, key := range ks {
			sg := bytesToInt8s([]byte(key))
			r := venn(sg)
			nd := 0
			miss, disc := []int{}, []int{}
			for m, c := range r.cnt {
				if c > 0 {
					nd++
				}
				if c == 0 {
					miss = append(miss, m)
				}
				if c > 1 {
					disc = append(disc, m)
				}
			}
			hist[fmt.Sprintf("dim%d faces=%d masks=%d conn=%v", d, r.nfaces, nd, r.conn)]++
			if slice {
				desc := ""
				if d == 0 {
					for _, v := range verts {
						if string(int8sToBytes(v.sg)) == key {
							p := pointFloat(v.x)
							desc = fmt.Sprintf("X=%.6f Y=%.6f", p[0], p[1])
						}
					}
				}
				fmt.Fprintf(W, "CELL dim=%d %s faces=%d masks=%d connected=%v venn=%v missing=%s disconnected=%s zeros=%s\n", d, desc, r.nfaces, nd, r.conn, r.venn, maskList(miss), maskList(disc), zeroNames(sg))
			}
			if r.venn {
				nV[d]++
				onFam := sg[famA] == 0 && sg[famB] == 0
				desc := ""
				if d == 0 {
					for _, v := range verts {
						if string(int8sToBytes(v.sg)) == key {
							p := pointFloat(v.x)
							desc = fmt.Sprintf("X=%.9f Y=%.9f a=%.9f", p[0], p[1], p[2])
						}
					}
				}
				fmt.Fprintf(W, "VENN dim=%d onFamilyLine=%v signA0plane=%d %s zeros=%s\n", d, onFam, sg[pa0], desc, zeroNames(sg))
			}
		}
	}
	hk := []string{}
	for k := range hist {
		hk = append(hk, k)
	}
	sort.Strings(hk)
	for _, k := range hk {
		fmt.Fprintf(W, "HIST %s : %d\n", k, hist[k])
	}
	fmt.Printf("Venn cells by dimension: 0:%d 1:%d 2:%d 3:%d\n", nV[0], nV[1], nV[2], nV[3])
	// structural statement: Venn <=> on the family line and on the far side of the a0 plane
	farSign := int8(0)
	for _, v := range verts {
		if v.sg[famA] == 0 && v.sg[famB] == 0 && v.sg[idxA] == 0 {
			farSign = v.sg[pa0]
		}
	}
	bad := 0
	onLine := 0
	for d := 0; d < 4; d++ {
		for key := range cells[d] {
			sg := bytesToInt8s([]byte(key))
			pred := sg[famA] == 0 && sg[famB] == 0 && sg[pa0] == farSign
			if sg[famA] == 0 && sg[famB] == 0 {
				onLine++
			}
			if pred != venn(sg).venn {
				bad++
			}
		}
	}
	if !slice {
		fmt.Printf("cells on the family line %d; cells where [Venn] != [on family line and sign(a0 plane) = %d] : %d\n", onLine, farSign, bad)
	}
	if !slice {
		// exact coordinates for an independent geometric check (check_cells_geometric.py)
		zs := func(z Zt) string { return fmt.Sprintf("%d,%d,%d,%d", z[0], z[1], z[2], z[3]) }
		for vi, v := range verts {
			r := venn(v.sg)
			nd := 0
			for _, c := range r.cnt {
				if c > 0 {
					nd++
				}
			}
			fmt.Fprintf(W, "VX %d %s %s %s %s | %d %d %v\n", vi, zs(v.x[0]), zs(v.x[1]), zs(v.x[2]), zs(v.x[3]), r.nfaces, nd, r.venn)
		}
		for q, e := range e1list {
			r := venn(e1sig[q])
			nd := 0
			for _, c := range r.cnt {
				if c > 0 {
					nd++
				}
			}
			fmt.Fprintf(W, "E1 %d %d | %d %d %v\n", e[0], e[1], r.nfaces, nd, r.venn)
		}
	}
	fmt.Printf("600-bit sign evaluations used: %d\n", nBig)
}

func planeOfTriple(i, j, k int) int { return int(tripPl[i][j][k]) }

func rank3(vs [][3]Zt) int {
	// rank over K of a list of vectors in K^3, by exact minors
	if len(vs) == 0 {
		return 0
	}
	for a := 0; a < len(vs); a++ {
		for b := a + 1; b < len(vs); b++ {
			for c := b + 1; c < len(vs); c++ {
				if !ziszero(det3([3][3]Zt{vs[a], vs[b], vs[c]})) {
					return 3
				}
			}
		}
	}
	for a := 0; a < len(vs); a++ {
		for b := a + 1; b < len(vs); b++ {
			cr := cross3(vs[a], vs[b])
			if !(ziszero(cr[0]) && ziszero(cr[1]) && ziszero(cr[2])) {
				return 2
			}
		}
	}
	return 1
}

func int8sToBytes(s []int8) []byte {
	b := make([]byte, len(s))
	for i, x := range s {
		b[i] = byte(x)
	}
	return b
}
func bytesToInt8s(b []byte) []int8 {
	s := make([]int8, len(b))
	for i, x := range b {
		s[i] = int8(x)
	}
	return s
}
func maskList(ms []int) string {
	if len(ms) == 0 {
		return "-"
	}
	parts := []string{}
	for _, m := range ms {
		s := ""
		for q := 0; q < 5; q++ {
			if m&(1<<q) != 0 {
				s += strconv.Itoa(q)
			}
		}
		parts = append(parts, "{"+s+"}")
	}
	return strings.Join(parts, ",")
}
func zeroNames(sg []int8) string {
	parts := []string{}
	for k, s := range sg {
		if s == 0 {
			parts = append(parts, strconv.Itoa(k))
		}
	}
	return strings.Join(parts, ",")
}
