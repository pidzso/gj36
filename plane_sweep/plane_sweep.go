// plane_sweep: exact decision of every cell of the planes a = const, over the whole plane of
// rotation centres, for symmetric Venn diagrams of five congruent a-by-1 rectangles (a = 1: squares).
//
// Establishes: Theorem A by the third program of Section 7 (mode slice, a = 1: the 160 lines form an
// arrangement with 8624 vertices, 18496 edges, 9873 faces; none of the 36993 cells is a Venn diagram),
// and the second, independent decision of the planes a = const after the proof of Theorems B and C
// (mode sweep: 8 critical values in (1, a0) and no Venn cell for 1 <= a <= a0; 114 critical values
// in (a0, 1.2] and exactly four Venn cells, the points (+-(a/2 - gamma), +-(1/2 - 1/sqrt5)), in every
// plane with a0 < a <= 1.2; mode slice at a = 3/2, 2, 10: the same four cells).
// The parameter here is the rotation centre in the frame of the first rectangle, not the centre of
// the first rectangle as in the paper; the two are related by an isometry.
//
// Build and run in this folder: go build, then
//   plane_sweep slice A global      decide every cell of the plane a = A (A rational, or a0)
//   plane_sweep sweep LO HI         critical values of a in (LO, HI) and every cell of the planes
//                                   a = LO, HI, each critical value and each midpoint;
//                                   sweep LO HI count only lists the critical values
//   plane_sweep ctrl                the claimed diagram at a few values of a and generic square positions
// Run time on a laptop core: slice 5 to 10 s; sweep 1 a0 2 min, a0 11/10 10 min, 11/10 6/5 13 min.
//
// Parametrisation: rectangle Q = [-a/2, a/2] x [-1/2, 1/2] fixed, rotation
// centre P = (p, q) in the frame of Q, squares Q_k = P + rho^k (Q - P).
// Field: K = Q(s), s = sin 72 deg, 16 s^4 - 20 s^2 + 5 = 0, exact rationals.
// Every combinatorial decision is the sign of a 3x3 concurrency determinant
// D(L1,L2,L3), which is affine in (p, q) (and in a).
package main

import (
	"fmt"
	"math"
	"math/big"
	"os"
	"sort"
	"strings"
	"time"
)

// ===================== field K =====================

type K [4]*big.Rat

var r54 = big.NewRat(5, 4)
var r516 = big.NewRat(5, 16)

func kz() K           { return K{new(big.Rat), new(big.Rat), new(big.Rat), new(big.Rat)} }
func kr(r *big.Rat) K { x := kz(); x[0].Set(r); return x }
func ki(n int64) K    { return kr(big.NewRat(n, 1)) }
func kq(a, b int64) K { return kr(big.NewRat(a, b)) }
func ks() K           { x := kz(); x[1].SetInt64(1); return x }

func (x K) Add(y K) K {
	z := kz()
	for i := 0; i < 4; i++ {
		z[i].Add(x[i], y[i])
	}
	return z
}
func (x K) Sub(y K) K {
	z := kz()
	for i := 0; i < 4; i++ {
		z[i].Sub(x[i], y[i])
	}
	return z
}
func (x K) Neg() K {
	z := kz()
	for i := 0; i < 4; i++ {
		z[i].Neg(x[i])
	}
	return z
}
func (x K) Mul(y K) K {
	var c [7]*big.Rat
	for i := range c {
		c[i] = new(big.Rat)
	}
	t := new(big.Rat)
	for i := 0; i < 4; i++ {
		if x[i].Sign() == 0 {
			continue
		}
		for j := 0; j < 4; j++ {
			if y[j].Sign() == 0 {
				continue
			}
			t.Mul(x[i], y[j])
			c[i+j].Add(c[i+j], t)
		}
	}
	for d := 6; d >= 4; d-- { // s^d = 5/4 s^(d-2) - 5/16 s^(d-4)
		if c[d].Sign() == 0 {
			continue
		}
		t.Mul(c[d], r54)
		c[d-2].Add(c[d-2], t)
		t.Mul(c[d], r516)
		c[d-4].Sub(c[d-4], t)
	}
	return K{c[0], c[1], c[2], c[3]}
}
func (x K) IsZero() bool {
	return x[0].Sign() == 0 && x[1].Sign() == 0 && x[2].Sign() == 0 && x[3].Sign() == 0
}
func (x K) Eq(y K) bool { return x.Sub(y).IsZero() }
func (x K) Key() string {
	return x[0].RatString() + "," + x[1].RatString() + "," + x[2].RatString() + "," + x[3].RatString()
}
func (x K) Inv() K {
	var m [4][5]*big.Rat
	col := x
	sv := ks()
	for j := 0; j < 4; j++ {
		for i := 0; i < 4; i++ {
			m[i][j] = new(big.Rat).Set(col[i])
		}
		col = col.Mul(sv)
	}
	for i := 0; i < 4; i++ {
		m[i][4] = new(big.Rat)
	}
	m[0][4].SetInt64(1)
	for c := 0; c < 4; c++ {
		p := -1
		for r := c; r < 4; r++ {
			if m[r][c].Sign() != 0 {
				p = r
				break
			}
		}
		if p < 0 {
			panic("Inv: singular")
		}
		m[c], m[p] = m[p], m[c]
		inv := new(big.Rat).Inv(m[c][c])
		for k := c; k < 5; k++ {
			m[c][k].Mul(m[c][k], inv)
		}
		for r := 0; r < 4; r++ {
			if r == c || m[r][c].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Set(m[r][c])
			for k := c; k < 5; k++ {
				t := new(big.Rat).Mul(f, m[c][k])
				m[r][k].Sub(m[r][k], t)
			}
		}
	}
	return K{m[0][4], m[1][4], m[2][4], m[3][4]}
}
func (x K) Div(y K) K { return x.Mul(y.Inv()) }

// float approximation with a rigorous (generous) error bound
type FE struct{ v, e float64 }

var spow [4]float64

func (x K) F() FE {
	v, a := 0.0, 0.0
	for i := 0; i < 4; i++ {
		if x[i].Sign() == 0 {
			continue
		}
		c, _ := x[i].Float64()
		if math.IsInf(c, 0) || math.IsNaN(c) {
			return FE{0, math.Inf(1)}
		}
		t := c * spow[i]
		v += t
		a += math.Abs(t)
	}
	return FE{v, a*1e-14 + 1e-300}
}

var bigS = map[uint]*big.Float{}

func getBigS(prec uint) *big.Float {
	if s, ok := bigS[prec]; ok {
		return s
	}
	p := prec + 64
	r5 := new(big.Float).SetPrec(p).SetInt64(5)
	r5.Sqrt(r5)
	t := new(big.Float).SetPrec(p).SetInt64(5)
	t.Add(t, r5)
	t.Quo(t, new(big.Float).SetPrec(p).SetInt64(8))
	t.Sqrt(t)
	bigS[prec] = t
	return t
}

var nBigSign int

func (x K) Sign() int {
	f := x.F()
	if !math.IsInf(f.e, 0) && math.Abs(f.v) > f.e {
		if f.v > 0 {
			return 1
		}
		return -1
	}
	if x.IsZero() {
		return 0
	}
	nBigSign++
	for _, prec := range []uint{400, 3000, 20000} {
		s := getBigS(prec)
		p := prec + 64
		v := new(big.Float).SetPrec(p)
		ab := new(big.Float).SetPrec(p)
		sp := new(big.Float).SetPrec(p).SetInt64(1)
		for i := 0; i < 4; i++ {
			c := new(big.Float).SetPrec(p).SetRat(x[i])
			t := new(big.Float).SetPrec(p).Mul(c, sp)
			v.Add(v, t)
			ab.Add(ab, new(big.Float).SetPrec(p).Abs(t))
			sp.Mul(sp, s)
		}
		// error <= ab * 2^-(prec-16)
		bound := new(big.Float).SetPrec(p).SetMantExp(ab, -int(prec)+16)
		av := new(big.Float).SetPrec(p).Abs(v)
		if av.Cmp(bound) > 0 {
			return v.Sign()
		}
	}
	panic("Sign: undecided nonzero element")
}

func (x K) Float() float64 { return x.F().v }

// ===================== geometry =====================

type V2 [2]K

var (
	nrm  [20]V2 // outward normals n = rho^k u_e
	wv   [20]V2 // n - u_e
	hc   [20]K  // offset constant part (1/2 for odd e, 0 for even e)
	ha   [20]K  // coefficient of a (1/2 for even e)
	dirI [20]int
	dsg  [20][20]int
)

func setupGeometry() {
	sv := ks()
	c72 := sv.Mul(sv).Mul(ki(2)).Sub(kq(3, 2)) // cos 72 = 2 s^2 - 3/2
	rho := [2][2]K{{c72, sv.Neg()}, {sv, c72}}
	mul := func(A, B [2][2]K) [2][2]K {
		var C [2][2]K
		for i := 0; i < 2; i++ {
			for j := 0; j < 2; j++ {
				C[i][j] = A[i][0].Mul(B[0][j]).Add(A[i][1].Mul(B[1][j]))
			}
		}
		return C
	}
	I := [2][2]K{{ki(1), ki(0)}, {ki(0), ki(1)}}
	pw := I
	var rk [5][2][2]K
	for k := 0; k < 5; k++ {
		rk[k] = pw
		pw = mul(pw, rho)
	}
	for i := 0; i < 2; i++ {
		for j := 0; j < 2; j++ {
			if !pw[i][j].Eq(I[i][j]) {
				panic("rho^5 != I")
			}
		}
	}
	us := []V2{{ki(1), ki(0)}, {ki(0), ki(1)}, {ki(-1), ki(0)}, {ki(0), ki(-1)}}
	for k := 0; k < 5; k++ {
		for e := 0; e < 4; e++ {
			i := 4*k + e
			u := us[e]
			n := V2{rk[k][0][0].Mul(u[0]).Add(rk[k][0][1].Mul(u[1])), rk[k][1][0].Mul(u[0]).Add(rk[k][1][1].Mul(u[1]))}
			nrm[i] = n
			wv[i] = V2{n[0].Sub(u[0]), n[1].Sub(u[1])}
			if e%2 == 0 {
				hc[i] = ki(0)
				ha[i] = kq(1, 2)
			} else {
				hc[i] = kq(1, 2)
				ha[i] = ki(0)
			}
			dirI[i] = (4*k + 5*e) % 20
			// check direction index against exact normal
			ang := float64(dirI[i]) * 18 * math.Pi / 180
			if math.Abs(n[0].Float()-math.Cos(ang)) > 1e-12 || math.Abs(n[1].Float()-math.Sin(ang)) > 1e-12 {
				panic("dir index mismatch")
			}
		}
	}
	for a := 0; a < 20; a++ {
		for b := 0; b < 20; b++ {
			d := ((dirI[b]-dirI[a])%20 + 20) % 20
			s := 0
			if d >= 1 && d <= 9 {
				s = 1
			} else if d >= 11 {
				s = -1
			}
			dsg[a][b] = s
			ex := det2(nrm[a], nrm[b]).Sign()
			if ex != s {
				panic("dsg mismatch")
			}
		}
	}
}

func det2(u, v V2) K { return u[0].Mul(v[1]).Sub(u[1].Mul(v[0])) }

// triple functions: D(i,j,l) = al*p + be*q + g0 + g1*a, for i<j<l
type TriF struct {
	al, be, g0, g1 K
}

var triF = map[int]*TriF{}

func tidx(i, j, l int) int { return i*400 + j*20 + l }

func setupTriples() {
	for i := 0; i < 20; i++ {
		for j := i + 1; j < 20; j++ {
			for l := j + 1; l < 20; l++ {
				djl := det2(nrm[j], nrm[l])
				dil := det2(nrm[i], nrm[l])
				dij := det2(nrm[i], nrm[j])
				// D = c_i djl - c_j dil + c_l dij, c = hc + ha*a + w.P
				comb := func(xi, xj, xl K) K {
					return xi.Mul(djl).Sub(xj.Mul(dil)).Add(xl.Mul(dij))
				}
				t := &TriF{
					al: comb(wv[i][0], wv[j][0], wv[l][0]),
					be: comb(wv[i][1], wv[j][1], wv[l][1]),
					g0: comb(hc[i], hc[j], hc[l]),
					g1: comb(ha[i], ha[j], ha[l]),
				}
				triF[tidx(i, j, l)] = t
			}
		}
	}
}

// ===================== slice =====================

type Ev struct {
	al, be, ga    K
	alf, bef, gaf FE
}

type Slice struct {
	a     K
	ev    []Ev
	triEv [8000]int32
	triSg [8000]int8
}

func newSlice(a K) *Slice {
	S := &Slice{a: a}
	keyIdx := map[string]int{}
	for i := 0; i < 20; i++ {
		for j := i + 1; j < 20; j++ {
			for l := j + 1; l < 20; l++ {
				t := tidx(i, j, l)
				f := triF[t]
				ga := f.g0.Add(f.g1.Mul(a))
				if f.al.IsZero() && f.be.IsZero() {
					S.triEv[t] = -1
					S.triSg[t] = int8(ga.Sign())
					continue
				}
				div := f.al
				if div.IsZero() {
					div = f.be
				}
				inv := div.Inv()
				na, nb, ng := f.al.Mul(inv), f.be.Mul(inv), ga.Mul(inv)
				key := na.Key() + "|" + nb.Key() + "|" + ng.Key()
				id, ok := keyIdx[key]
				if !ok {
					id = len(S.ev)
					keyIdx[key] = id
					S.ev = append(S.ev, Ev{na, nb, ng, na.F(), nb.F(), ng.F()})
				}
				S.triEv[t] = int32(id)
				S.triSg[t] = int8(div.Sign())
			}
		}
	}
	return S
}

func (S *Slice) sgnD(x, y, z int, sv []int8) int {
	if x == y || y == z || x == z {
		return 0
	}
	par := 1
	if x > y {
		x, y = y, x
		par = -par
	}
	if y > z {
		y, z = z, y
		par = -par
	}
	if x > y {
		x, y = y, x
		par = -par
	}
	t := tidx(x, y, z)
	e := S.triEv[t]
	if e < 0 {
		return par * int(S.triSg[t])
	}
	return par * int(S.triSg[t]) * int(sv[e])
}

type Pt struct {
	p, q   K
	pf, qf FE
}

func mkPt(p, q K) Pt { return Pt{p, q, p.F(), q.F()} }

func affSign(al, be, ga K, alf, bef, gaf FE, P Pt) int {
	v := alf.v*P.pf.v + bef.v*P.qf.v + gaf.v
	e := math.Abs(alf.v)*P.pf.e + alf.e*math.Abs(P.pf.v) + alf.e*P.pf.e +
		math.Abs(bef.v)*P.qf.e + bef.e*math.Abs(P.qf.v) + bef.e*P.qf.e + gaf.e +
		1e-15*(math.Abs(alf.v*P.pf.v)+math.Abs(bef.v*P.qf.v)+math.Abs(gaf.v))
	if !math.IsInf(e, 0) && !math.IsNaN(e) && math.Abs(v) > e {
		if v > 0 {
			return 1
		}
		return -1
	}
	return al.Mul(P.p).Add(be.Mul(P.q)).Add(ga).Sign()
}

func (S *Slice) svAt(P Pt) []int8 {
	sv := make([]int8, len(S.ev))
	for i, e := range S.ev {
		sv[i] = int8(affSign(e.al, e.be, e.ga, e.alf, e.bef, e.gaf, P))
	}
	return sv
}

// ===================== Venn check from a sign vector =====================

type VRes struct {
	connected bool
	V, E, F   int
	distinct  int
	venn      bool
	triple    int // vertices on boundaries of >= 3 distinct squares
	maxSq     int
	cornerOn  int
}

func (S *Slice) venn(sv []int8) VRes {
	side := func(c, a, b int) int { return -S.sgnD(c, a, b, sv) * dsg[a][b] }
	keyOf := func(a, o int) uint32 {
		m := uint32(1)<<uint(a) | uint32(1)<<uint(o)
		for L := 0; L < 20; L++ {
			if L == a || L == o {
				continue
			}
			if side(L, a, o) == 0 {
				m |= 1 << uint(L)
			}
		}
		return m
	}
	vid := map[uint32]int{}
	var vkeys []uint32
	getV := func(k uint32) int {
		if id, ok := vid[k]; ok {
			return id
		}
		vid[k] = len(vkeys)
		vkeys = append(vkeys, k)
		return len(vkeys) - 1
	}
	type HE struct{ from, to, dir, line int }
	var hes []HE
	for a := 0; a < 20; a++ {
		k, e := a/4, a%4
		prv, nxt := k*4+(e+3)%4, k*4+(e+1)%4
		others := []int{prv, nxt}
		for b := 0; b < 20; b++ {
			if b/4 == k {
				continue
			}
			if side(prv, a, b) > 0 || side(nxt, a, b) > 0 {
				continue
			}
			kb, eb := b/4, b%4
			bp, bn := kb*4+(eb+3)%4, kb*4+(eb+1)%4
			if side(bp, a, b) > 0 || side(bn, a, b) > 0 {
				continue
			}
			others = append(others, b)
		}
		keys := make([]uint32, len(others))
		for i, o := range others {
			keys[i] = keyOf(a, o)
		}
		idx := make([]int, len(others))
		for i := range idx {
			idx[i] = i
		}
		sort.SliceStable(idx, func(x, y int) bool {
			i, j := idx[x], idx[y]
			if keys[i] == keys[j] {
				return false
			}
			s := side(others[j], a, others[i]) * dsg[a][others[j]]
			if s == 0 {
				panic("order tie with different keys")
			}
			return s < 0
		})
		// verify total order consistency (pairwise) to be safe
		for x := 0; x+1 < len(idx); x++ {
			i, j := idx[x], idx[x+1]
			if keys[i] != keys[j] {
				if side(others[j], a, others[i])*dsg[a][others[j]] >= 0 {
					panic("order not sorted")
				}
			}
		}
		var seq []uint32
		for _, i := range idx {
			if len(seq) == 0 || seq[len(seq)-1] != keys[i] {
				seq = append(seq, keys[i])
			}
		}
		for _, kk := range seq { // duplicates of a key must be contiguous
			_ = kk
		}
		cnt := map[uint32]int{}
		for _, kk := range seq {
			cnt[kk]++
			if cnt[kk] > 1 {
				panic("key not contiguous")
			}
		}
		f, l := seq[0], seq[len(seq)-1]
		pb, nb := uint32(1)<<uint(prv), uint32(1)<<uint(nxt)
		if !((f&pb != 0 && l&nb != 0) || (f&nb != 0 && l&pb != 0)) || len(seq) < 2 {
			panic("corners not at ends")
		}
		for x := 0; x+1 < len(seq); x++ {
			u, v := getV(seq[x]), getV(seq[x+1])
			hes = append(hes, HE{u, v, (dirI[a] + 5) % 20, a}, HE{v, u, (dirI[a] + 15) % 20, a})
		}
	}
	nV := len(vkeys)
	// connectivity
	par := make([]int, nV)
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
	for _, h := range hes {
		par[find(h.from)] = find(h.to)
	}
	comps := 0
	for i := 0; i < nV; i++ {
		if find(i) == i {
			comps++
		}
	}
	res := VRes{V: nV, E: len(hes) / 2}
	for _, k := range vkeys {
		sq := 0
		for s := 0; s < 5; s++ {
			if k&(0xF<<uint(4*s)) != 0 {
				sq++
			}
		}
		if sq >= 3 {
			res.triple++
		}
		if sq > res.maxSq {
			res.maxSq = sq
		}
		for s := 0; s < 5; s++ { // a corner of square s (2 of its lines) also on another boundary
			b := (k >> uint(4*s)) & 0xF
			if b&(b-1) != 0 && sq >= 2 {
				res.cornerOn++
			}
		}
	}
	if comps != 1 {
		return res
	}
	res.connected = true
	out := make([][]int, nV)
	for i, h := range hes {
		out[h.from] = append(out[h.from], i)
	}
	pos := make([]int, len(hes))
	for v := 0; v < nV; v++ {
		o := out[v]
		sort.Slice(o, func(x, y int) bool { return hes[o[x]].dir < hes[o[y]].dir })
		for x := 0; x < len(o); x++ {
			if x > 0 && hes[o[x]].dir == hes[o[x-1]].dir {
				panic("two half-edges with the same direction at a vertex")
			}
			pos[o[x]] = x
		}
	}
	next := func(h int) int {
		v := hes[h].to
		tw := h ^ 1
		o := out[v]
		i := pos[tw]
		return o[(i-1+len(o))%len(o)]
	}
	faceOf := make([]int, len(hes))
	for i := range faceOf {
		faceOf[i] = -1
	}
	var turn []int
	nF := 0
	for h0 := range hes {
		if faceOf[h0] >= 0 {
			continue
		}
		sum := 0
		cur := h0
		for {
			faceOf[cur] = nF
			n := next(cur)
			t := ((hes[n].dir-hes[cur].dir)%20 + 20) % 20
			if t > 10 {
				t -= 20
			}
			if t == 10 {
				panic("reversal in face walk")
			}
			sum += t
			cur = n
			if cur == h0 {
				break
			}
		}
		turn = append(turn, sum)
		nF++
	}
	outer := -1
	for f, s := range turn {
		if s == -20 {
			if outer >= 0 {
				panic("two outer faces")
			}
			outer = f
		} else if s != 20 {
			panic(fmt.Sprintf("bad turning sum %d", s))
		}
	}
	if outer < 0 {
		panic("no outer face")
	}
	res.F = nF
	if nV-res.E+nF != 2 {
		panic("Euler failed")
	}
	mem := make([]int, nF)
	for i := range mem {
		mem[i] = -1
	}
	fh := make([][]int, nF)
	for h := range hes {
		fh[faceOf[h]] = append(fh[faceOf[h]], h)
	}
	mem[outer] = 0
	queue := []int{outer}
	for len(queue) > 0 {
		f := queue[0]
		queue = queue[1:]
		for _, h := range fh[f] {
			g := faceOf[h^1]
			want := mem[f] ^ (1 << uint(hes[h].line/4))
			if mem[g] < 0 {
				mem[g] = want
				queue = append(queue, g)
			} else if mem[g] != want {
				panic("membership inconsistent")
			}
		}
	}
	for h, he := range hes {
		in := (he.dir == (dirI[he.line]+5)%20)
		bit := mem[faceOf[h]]>>uint(he.line/4)&1 == 1
		if in != bit {
			panic("left-side membership mismatch")
		}
	}
	ds := map[int]bool{}
	for _, m := range mem {
		ds[m] = true
	}
	res.distinct = len(ds)
	res.venn = nF == 32 && len(ds) == 32
	return res
}

// ===================== cell enumeration of one slice =====================

type Box struct{ p0, p1, q0, q1 K }

type CellInfo struct {
	dim  int
	pf   [2]float64
	desc string
}

type SliceResult struct {
	nEv, nVert, nPieces             int
	uniq                            [3]int
	vennCells                       []CellInfo
	hist                            map[string]int
	euler                           string
}

func inBox(P Pt, B Box) bool {
	return P.p.Sub(B.p0).Sign() >= 0 && B.p1.Sub(P.p).Sign() >= 0 && P.q.Sub(B.q0).Sign() >= 0 && B.q1.Sub(P.q).Sign() >= 0
}

// enumerate all sign vectors realised by points of the closed box B
// (global = choose the box after computing all vertices).
func (S *Slice) enumerate(B *Box, global bool, verbose bool) SliceResult {
	nE := len(S.ev)
	type Vert struct {
		P  Pt
		sv []int8
	}
	var verts []Vert
	vkey := map[string]int{}
	onLine := make([][]int, nE) // vertex ids per line
	// vertices
	for i := 0; i < nE; i++ {
		for j := i + 1; j < nE; j++ {
			ei, ej := S.ev[i], S.ev[j]
			// float prefilter for box
			if !global {
				df := ei.alf.v*ej.bef.v - ej.alf.v*ei.bef.v
				if math.Abs(df) > 1e-9 {
					pf := (ei.bef.v*ej.gaf.v - ej.bef.v*ei.gaf.v) / df
					qf := (ej.alf.v*ei.gaf.v - ei.alf.v*ej.gaf.v) / df
					if pf < B.p0.Float()-1e-6 || pf > B.p1.Float()+1e-6 || qf < B.q0.Float()-1e-6 || qf > B.q1.Float()+1e-6 {
						continue
					}
				}
			}
			det := ei.al.Mul(ej.be).Sub(ej.al.Mul(ei.be))
			if det.IsZero() {
				continue
			}
			inv := det.Inv()
			p := ei.be.Mul(ej.ga).Sub(ej.be.Mul(ei.ga)).Mul(inv)
			q := ej.al.Mul(ei.ga).Sub(ei.al.Mul(ej.ga)).Mul(inv)
			P := mkPt(p, q)
			if !global && !inBox(P, *B) {
				continue
			}
			k := p.Key() + "|" + q.Key()
			if _, ok := vkey[k]; ok {
				continue
			}
			vkey[k] = len(verts)
			verts = append(verts, Vert{P: P})
		}
	}
	if global {
		R := 1.0
		for _, v := range verts {
			R = math.Max(R, math.Max(math.Abs(v.P.pf.v), math.Abs(v.P.qf.v)))
		}
		Ri := int64(math.Ceil(R)) + 1
		*B = Box{ki(-Ri), ki(Ri), ki(-Ri), ki(Ri)}
		for _, v := range verts {
			if !inBox(v.P, *B) {
				panic("vertex outside global box")
			}
		}
	}
	for id := range verts {
		sv := S.svAt(verts[id].P)
		verts[id].sv = sv
		nz := 0
		for l, s := range sv {
			if s == 0 {
				onLine[l] = append(onLine[l], id)
				nz++
			}
		}
		if nz < 2 {
			panic("vertex on fewer than 2 lines")
		}
	}
	sumT := 0
	for _, v := range verts {
		for _, x := range v.sv {
			if x == 0 {
				sumT++
			}
		}
		sumT--
	}
	if global {
		fmt.Printf("line-arrangement formula: faces = 1 + n + sum(t_v - 1) = %d ; edges = n + sum t_v = %d\n", 1+nE+sumT, nE+sumT+len(verts))
	}
	uniq := map[string]int{} // sv -> dim
	ex := map[string]Pt{}
	exDesc := map[string]string{}
	add := func(sv []int8, dim int, P Pt, desc string) {
		k := string(func() []byte {
			b := make([]byte, len(sv))
			for i, s := range sv {
				b[i] = byte(s + 1)
			}
			return b
		}())
		if _, ok := uniq[k]; !ok {
			uniq[k] = dim
			ex[k] = P
			exDesc[k] = desc
		}
	}
	for _, v := range verts {
		add(v.sv, 2, v.P, "vertex")
	}
	// box lines: p = p0, p = p1, q = q0, q = q1 as (al, be, ga)
	boxL := [][3]K{{ki(1), ki(0), B.p0.Neg()}, {ki(1), ki(0), B.p1.Neg()}, {ki(0), ki(1), B.q0.Neg()}, {ki(0), ki(1), B.q1.Neg()}}
	nPieces := 0
	// count of event-line pieces for Euler-type check
	for l := 0; l < nE; l++ {
		e := S.ev[l]
		var bps []Pt
		for _, id := range onLine[l] {
			bps = append(bps, verts[id].P)
		}
		for _, bl := range boxL {
			det := e.al.Mul(bl[1]).Sub(bl[0].Mul(e.be))
			if det.IsZero() {
				continue
			}
			inv := det.Inv()
			p := e.be.Mul(bl[2]).Sub(bl[1].Mul(e.ga)).Mul(inv)
			q := bl[0].Mul(e.ga).Sub(e.al.Mul(bl[2])).Mul(inv)
			P := mkPt(p, q)
			if inBox(P, *B) {
				bps = append(bps, P)
			}
		}
		if len(bps) == 0 {
			continue // line misses the closed box
		}
		// parameter along direction (-be, al)
		par := make([]K, len(bps))
		for i, P := range bps {
			par[i] = e.al.Mul(P.q).Sub(e.be.Mul(P.p))
		}
		idx := make([]int, len(bps))
		for i := range idx {
			idx[i] = i
		}
		sort.Slice(idx, func(x, y int) bool { return par[idx[x]].Sub(par[idx[y]]).Sign() < 0 })
		var sorted []Pt
		for x, i := range idx {
			if x > 0 && par[i].Eq(par[idx[x-1]]) {
				continue
			}
			sorted = append(sorted, bps[i])
		}
		for _, P := range sorted { // breakpoints (box crossings are edge points)
			sv := S.svAt(P)
			if sv[l] != 0 {
				panic("breakpoint not on its line")
			}
			nz := 0
			for _, s := range sv {
				if s == 0 {
					nz++
				}
			}
			dim := 1
			if nz >= 2 {
				dim = 2
			}
			add(sv, dim, P, "breakpoint")
		}
		for x := 0; x+1 < len(sorted); x++ {
			A, Bp := sorted[x], sorted[x+1]
			half := kq(1, 2)
			M := mkPt(A.p.Add(Bp.p).Mul(half), A.q.Add(Bp.q).Mul(half))
			sv := S.svAt(M)
			for i, s := range sv {
				if (s == 0) != (i == l) {
					panic("edge midpoint incidence wrong")
				}
			}
			nPieces++
			add(sv, 1, M, "edge")
			for _, sg := range []int8{1, -1} {
				f := make([]int8, len(sv))
				copy(f, sv)
				f[l] = sg
				add(f, 0, M, fmt.Sprintf("face side %d of line %d", sg, l))
			}
		}
	}
	// box centre (covers the case of no line in the box)
	half := kq(1, 2)
	C := mkPt(B.p0.Add(B.p1).Mul(half), B.q0.Add(B.q1).Mul(half))
	add(S.svAt(C), -1, C, "box centre")
	res := SliceResult{nEv: nE, nVert: len(verts), nPieces: nPieces, hist: map[string]int{}}
	for k, dim := range uniq {
		sv := make([]int8, len(k))
		for i := range k {
			sv[i] = int8(k[i]) - 1
		}
		d := dim
		if d < 0 {
			nz := 0
			for _, s := range sv {
				if s == 0 {
					nz++
				}
			}
			d = 0
			if nz == 1 {
				d = 1
			} else if nz >= 2 {
				d = 2
			}
		}
		res.uniq[d]++
		r := S.venn(sv)
		hk := fmt.Sprintf("conn=%v F=%d distinct=%d", r.connected, r.F, r.distinct)
		res.hist[hk]++
		if r.venn {
			P := ex[k]
			res.vennCells = append(res.vennCells, CellInfo{dim: 2 - d, pf: [2]float64{P.pf.v, P.qf.v}, desc: fmt.Sprintf("%s V=%d E=%d F=%d triple=%d maxSq=%d", exDesc[k], r.V, r.E, r.F, r.triple, r.maxSq)})
		}
	}
	return res
}

// ===================== sweep over a =====================

type Plane struct {
	al, be, g0, g1 K
	f              [4]float64
}

func sweep(lo, hi K) {
	// distinct planes D = al p + be q + g0 + g1 a (normalised), and constant triples
	var pl []Plane
	keys := map[string]bool{}
	var crit []K
	addCrit := func(x K) {
		if x.Sub(lo).Sign() > 0 && hi.Sub(x).Sign() > 0 {
			crit = append(crit, x)
		}
	}
	nConstRoots := 0
	for _, f := range triF {
		if f.al.IsZero() && f.be.IsZero() {
			if !f.g1.IsZero() {
				addCrit(f.g0.Neg().Div(f.g1))
				nConstRoots++
			} else if f.g0.IsZero() {
				panic("identically concurrent triple")
			}
			continue
		}
		div := f.al
		if div.IsZero() {
			div = f.be
		}
		inv := div.Inv()
		P := Plane{f.al.Mul(inv), f.be.Mul(inv), f.g0.Mul(inv), f.g1.Mul(inv), [4]float64{}}
		k := P.al.Key() + "|" + P.be.Key() + "|" + P.g0.Key() + "|" + P.g1.Key()
		if keys[k] {
			continue
		}
		keys[k] = true
		P.f = [4]float64{P.al.Float(), P.be.Float(), P.g0.Float(), P.g1.Float()}
		pl = append(pl, P)
	}
	n := len(pl)
	fmt.Printf("distinct planes in (p,q,a): %d; constant-triple roots: %d\n", n, nConstRoots)
	lof, hif := lo.Float(), hi.Float()
	nPar, nTri := 0, 0
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			A, B := pl[i], pl[j]
			if A.al.Eq(B.al) && A.be.Eq(B.be) { // parallel in every slice
				dg1 := A.g1.Sub(B.g1)
				if !dg1.IsZero() {
					addCrit(B.g0.Sub(A.g0).Div(dg1))
					nPar++
				}
				continue
			}
			for l := j + 1; l < n; l++ {
				C := pl[l]
				// det [[al,be,g0+g1 a]] = d0 + a d1
				m := func(x, y, z [4]float64, c int) float64 {
					return x[0]*(y[1]*z[c]-y[c]*z[1]) - x[1]*(y[0]*z[c]-y[c]*z[0]) + x[c]*(y[0]*z[1]-y[1]*z[0])
				}
				d1f := m(A.f, B.f, C.f, 3)
				d0f := m(A.f, B.f, C.f, 2)
				if math.Abs(d1f) > 1e-3 {
					r := -d0f / d1f
					if r < lof-1e-4*(1+math.Abs(r)) || r > hif+1e-4*(1+math.Abs(r)) {
						continue
					}
				}
				det := func(g func(P Plane) K) K {
					return A.al.Mul(B.be.Mul(g(C)).Sub(g(B).Mul(C.be))).Sub(A.be.Mul(B.al.Mul(g(C)).Sub(g(B).Mul(C.al)))).Add(g(A).Mul(B.al.Mul(C.be).Sub(B.be.Mul(C.al))))
				}
				d1 := det(func(P Plane) K { return P.g1 })
				d0 := det(func(P Plane) K { return P.g0 })
				if d1.IsZero() {
					if d0.IsZero() {
						// concurrent for all a (or pairwise structure degenerate): no event
						continue
					}
					continue
				}
				addCrit(d0.Neg().Div(d1))
				nTri++
			}
		}
	}
	// sort and dedupe
	sort.Slice(crit, func(x, y int) bool { return crit[x].Sub(crit[y]).Sign() < 0 })
	var cs []K
	for _, c := range crit {
		if len(cs) == 0 || !cs[len(cs)-1].Eq(c) {
			cs = append(cs, c)
		}
	}
	fmt.Printf("critical values in (lo,hi): %d distinct (from %d triple roots, %d parallel roots)\n", len(cs), nTri, nPar)
	if len(os.Args) > 4 && os.Args[4] == "count" {
		for _, c := range cs {
			fmt.Printf("  crit %.12f\n", c.Float())
		}
		return
	}
	pts := []K{lo}
	prev := lo
	for _, c := range cs {
		pts = append(pts, prev.Add(c).Mul(kq(1, 2)), c)
		prev = c
	}
	pts = append(pts, prev.Add(hi).Mul(kq(1, 2)), hi)
	totalV := 0
	for i, a := range pts {
		S := newSlice(a)
		var B Box
		r := S.enumerate(&B, true, false)
		nu := r.uniq[0] + r.uniq[1] + r.uniq[2]
		kind := "crit"
		if i%2 == 1 {
			kind = "mid"
		}
		if i == 0 || i == len(pts)-1 {
			kind = "end"
		}
		fmt.Printf("a=%.12f %s events=%d cells=%d venn=%d\n", a.Float(), kind, r.nEv, nu, len(r.vennCells))
		for _, c := range r.vennCells {
			fmt.Printf("   dim=%d P=(%.10f,%.10f) %s\n", c.dim, c.pf[0], c.pf[1], c.desc)
		}
		totalV += len(r.vennCells)
	}
	fmt.Printf("slices=%d total venn cells=%d\n", len(pts), totalV)
}

// ===================== main =====================

func parseA(s string) K {
	if s == "a0" {
		sv := ks()
		num := sv.Mul(sv).Mul(ki(24)).Sub(ki(14)) // 1 + 3 sqrt5, sqrt5 = 8 s^2 - 5
		return num.Div(sv.Mul(ki(8)))
	}
	r, ok := new(big.Rat).SetString(s)
	if !ok {
		panic("bad a")
	}
	return kr(r)
}

func claimedP(a K) Pt {
	sv := ks()
	c := sv.Mul(kq(2, 5))
	invr5 := sv.Mul(sv).Mul(ki(8)).Sub(ki(5)).Mul(kq(1, 5))
	return mkPt(c.Sub(a.Mul(kq(1, 2))), invr5.Sub(kq(1, 2)))
}

func main() {
	sf := math.Sin(72 * math.Pi / 180)
	spow = [4]float64{1, sf, sf * sf, sf * sf * sf}
	t0 := time.Now()
	setupGeometry()
	setupTriples()
	mode := os.Args[1]
	switch mode {
	case "ctrl":
		a0 := parseA("a0")
		// 80 a^4 - 200 a^2 + 121 = 0
		a2 := a0.Mul(a0)
		chk := a2.Mul(a2).Mul(ki(80)).Sub(a2.Mul(ki(200))).Add(ki(121))
		fmt.Printf("a0 = %.15f ; 80a^4-200a^2+121 == 0 : %v\n", a0.Float(), chk.IsZero())
		for _, as := range []string{"1", "1005/1000", "51/50", "101/100", "a0", "1013/1000", "10131/10000", "10132/10000", "3/2", "2", "10", "1000"} {
			a := parseA(as)
			S := newSlice(a)
			P := claimedP(a)
			r := S.venn(S.svAt(P))
			fmt.Printf("claimed position a=%s (%.6f): P=(%.7f,%.7f) events=%d conn=%v V=%d E=%d F=%d distinct=%d triple=%d maxSq=%d cornerOnBoundary=%d VENN=%v\n",
				as, a.Float(), P.pf.v, P.qf.v, len(S.ev), r.connected, r.V, r.E, r.F, r.distinct, r.triple, r.maxSq, r.cornerOn, r.venn)
		}
		S := newSlice(ki(1))
		for _, pq := range [][2]int64{{1, 10}, {1, 20}, {3, 10}, {1, 7}} {
			P := mkPt(kq(pq[0], pq[1]), kq(1, 20))
			r := S.venn(S.svAt(P))
			fmt.Printf("square a=1 generic P=(%d/%d,1/20): conn=%v V=%d E=%d F=%d distinct=%d VENN=%v\n", pq[0], pq[1], r.connected, r.V, r.E, r.F, r.distinct, r.venn)
		}
	case "slice":
		a := parseA(os.Args[2])
		S := newSlice(a)
		nconst := 0
		for t := 0; t < 8000; t++ {
			if S.triEv[t] < 0 {
				nconst++
			}
		}
		var B Box
		global := os.Args[3] == "global"
		if !global {
			B = Box{parseA(os.Args[4]), parseA(os.Args[5]), parseA(os.Args[6]), parseA(os.Args[7])}
		}
		r := S.enumerate(&B, global, true)
		fmt.Printf("slice a=%s (%.9f) mode=%s box=[%.4f,%.4f]x[%.4f,%.4f]\n", os.Args[2], a.Float(), os.Args[3], B.p0.Float(), B.p1.Float(), B.q0.Float(), B.q1.Float())
		fmt.Printf("event lines=%d (constant-sign triples incl. unused index slots ignored), vertices=%d, edge pieces=%d\n", r.nEv, r.nVert, r.nPieces)
		fmt.Printf("unique sign vectors: faces=%d edges=%d vertices=%d total=%d\n", r.uniq[0], r.uniq[1], r.uniq[2], r.uniq[0]+r.uniq[1]+r.uniq[2])
		keys := []string{}
		for k := range r.hist {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		for _, k := range keys {
			fmt.Printf("  %s : %d\n", k, r.hist[k])
		}
		fmt.Printf("VENN cells: %d\n", len(r.vennCells))
		for _, c := range r.vennCells {
			fmt.Printf("  dim=%d P=(%.10f,%.10f) %s\n", c.dim, c.pf[0], c.pf[1], c.desc)
		}
		fmt.Printf("bigSign fallbacks=%d time=%.1fs\n", nBigSign, time.Since(t0).Seconds())
	case "sweep":
		lo, hi := parseA(os.Args[2]), parseA(os.Args[3])
		sweep(lo, hi)
		fmt.Printf("time=%.1fs\n", time.Since(t0).Seconds())
	default:
		fmt.Println(strings.Join(os.Args, " "))
	}
}
