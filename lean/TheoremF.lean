/-
TheoremF.lean: the explicit diagram of Theorem F of "Venn diagrams of five and six squares" (Proposition 6.3,
the six squares P_0, ..., P_5 with rational vertices of the supplementary file six_squares.txt), as
far as exact rational arithmetic goes.

What is formalized, for the six squares P_0, ..., P_5 with the vertices of six_squares.txt, in the
order of the file:
* each quadrilateral is a square: its four sides have the same squared length (614773/50000,
  830561/125000, 3024153/500000, 211909/50000, 1361497/100000, 2765657/500000) and all four angles
  are right angles; no two of the six squares are parallel;
* the boundaries, as subsets of the real plane R^2 (unions of the four closed sides), meet exactly
  in the finite sets computed by exact intersection of the sides: for every pair i != j,
  bd P_i cap bd P_j is the image of an explicit finite set of rational points, every such point is
  the meeting point of two non-parallel sides at parameters strictly between 0 and 1 along both
  (a transversal crossing in the relative interiors of the two sides); the numbers of common points
  of the pairs 01, 02, 03, 04, 05, 12, 13, 14, 15, 23, 24, 25, 34, 35, 45 are
  4, 4, 4, 4, 2, 8, 6, 4, 8, 6, 4, 2, 2, 4, 4; exactly 58 points of the plane lie on two or more of
  the boundaries, 54 of them on exactly two and 4 on exactly three, no point lies on four; the sets
  of boundaries through the four points on three are {0,1,2}, {0,2,3}, {1,2,5}, {1,3,5}, and at
  such a point every two of the three boundaries cross transversally in the relative interiors of
  a side of each; no vertex of a square lies on another boundary;
* for each of the 64 labels there is an explicit rational point that lies in the interior of exactly
  the squares of the label and in the exterior of the others, so the family is an independent
  family. Interior and exterior of a square with vertices listed counterclockwise are taken in their
  half-plane description: p is interior iff it lies strictly to the left of all four directed sides,
  and exterior iff it lies strictly to the right of at least one of them (the vertices of all six
  squares are listed counterclockwise; this is checked in `ccw`);
* the arithmetic of the face count: with 54 and 4 points on two and three curves and 24 vertices of
  squares, 54 + 4 + 24 = 82, (4 * 54 + 6 * 4 + 2 * 24) / 2 = 144 and 144 - 82 + 2 = 64;
* the union of the six boundaries is a connected subset of R^2 (`propF_union_connected`) and, with
  the plane graph and Euler's formula as named hypotheses, there are 64 faces, one for each label
  (`theoremF_venn_counting`); the arithmetic of Remark 6.4.

Not formalized: the plane graph of the boundaries with the degrees of its vertices and Euler's
formula (named hypotheses of the counting step), hence not the Venn property itself; the
equivalence of the half-plane description with the topological interior and exterior of the closed
square.
-/
import Mathlib

set_option Elab.async false

namespace GJ36F

/-- Points of the rational plane. -/
abbrev Q2 := ℚ × ℚ

/-- The cross product `u x v = u_1 v_2 - u_2 v_1`. -/
def cr (u v : Q2) : ℚ := u.1 * v.2 - u.2 * v.1

def dot (u v : Q2) : ℚ := u.1 * v.1 + u.2 * v.2

/-- `orient a b p > 0` iff `p` is strictly to the left of the directed line from `a` to `b`. -/
def orient (a b p : Q2) : ℚ := cr (b - a) (p - a)

/-- Parameters of the meeting point of the lines `AB` and `CD`, along `AB` and along `CD`. -/
def tpar (A B C D : Q2) : ℚ := cr (C - A) (D - C) / cr (B - A) (D - C)
def upar (A B C D : Q2) : ℚ := cr (C - A) (B - A) / cr (B - A) (D - C)

/-- The meeting point of the lines `AB` and `CD`. -/
def xpt (A B C D : Q2) : Q2 := A + tpar A B C D • (B - A)

/-- The closed segments `AB` and `CD` cross transversally in their relative interiors, at `xpt`. -/
def crosses (A B C D : Q2) : Bool :=
  decide (cr (B - A) (D - C) ≠ 0) && decide (0 < tpar A B C D) && decide (tpar A B C D < 1) &&
    decide (0 < upar A B C D) && decide (upar A B C D < 1) &&
    decide (xpt A B C D = C + upar A B C D • (D - C))

/-- A certificate that the closed segments `AB` and `CD` are disjoint: `C` and `D` lie strictly on
the same side of the line `AB`, or `A` and `B` strictly on the same side of the line `CD`. -/
def sep (A B C D : Q2) : Bool :=
  decide (0 < orient A B C * orient A B D) || decide (0 < orient C D A * orient C D B)

def check (A B C D : Q2) : Bool := crosses A B C D || sep A B C D

/-! ### The squares -/

/-- The vertices of the square `P_i` of Proposition 6.3, in the order of six_squares.txt. -/
def vF : Fin 6 -> Fin 4 -> Q2 :=
  ![![((1243006499935908676007580193139069907973658774349352954501350063467502193216765875729194037/449867043931361853812868901273081771575209808138933013696984522690434174929528320000000000), (-12066653029387724008650257543304200348557274846404108481970344523875997681274790242476696936931375465944176754985421875597903588328527/6473398951094575467652158079082681058664660120415692536077504464263114850389857658470216391557712540899083719917480861989760000000000)), ((641984129243609239313587341038232661149178470675738448202178741153082135510916040209194037/449867043931361853812868901273081771575209808138933013696984522690434174929528320000000000), (8920106370060889657478038949081851643633553263983566719992924949265020663689128286283744604498728591650652664987051078972898331671473/6473398951094575467652158079082681058664660120415692536077504464263114850389857658470216391557712540899083719917480861989760000000000)), ((-816484827181865890747733636889098442297651727310682382203445081409305459610614773230805963/449867043931361853812868901273081771575209808138933013696984522690434174929528320000000000), (271645371398536832694755755427389749257567343108201491793378985009499223568278454567535505377624637009476815177296647354578971671473/6473398951094575467652158079082681058664660120415692536077504464263114850389857658470216391557712540899083719917480861989760000000000)), ((-215462456489566454053740784788261195473171423637067875904273759094885401904764937710805963/449867043931361853812868901273081771575209808138933013696984522690434174929528320000000000), (-20715114028050076833433540736958662242933260767279473710169890488131519121395640074192906036052479420585352604795176307216222948328527/6473398951094575467652158079082681058664660120415692536077504464263114850389857658470216391557712540899083719917480861989760000000000))],
    ![((279161906902518155347863007950597377540884498823993584221033281125033395051306477683255189897640175246540336973897009253631176245754203303107423/328635954981081022108180164742344355099450630084446210785256634268917640715255057950059831704613484435210532769964534753084300287011712000000000), (154337258565802724116864509738752389668602147970326459513586157253813883118572848213870979899814027752545351873647672175033183865332694951285927/328635954981081022108180164742344355099450630084446210785256634268917640715255057950059831704613484435210532769964534753084300287011712000000000)), ((-561488865939087099204861853460319482803510212932019822967653189334857929898315960552997859602761117938728205851672270644758463888421755992892577/328635954981081022108180164742344355099450630084446210785256634268917640715255057950059831704613484435210532769964534753084300287011712000000000), (258843492249786489147265802126817894590227448337180354543297766951329692866023956641990006381881115802942301294496394226513991356602419367285927/328635954981081022108180164742344355099450630084446210785256634268917640715255057950059831704613484435210532769964534753084300287011712000000000)), ((-665995099623070864235263145848384987725135513298873717997364799032373739645767068981116886084828205989125155272520992696239271379691480408892577/328635954981081022108180164742344355099450630084446210785256634268917640715255057950059831704613484435210532769964534753084300287011712000000000), (-581807280591818765405459059284098965754167263418833052645388703508561632083598481594263043118520177382326241531072885671875648777573539928714073/328635954981081022108180164742344355099450630084446210785256634268917640715255057950059831704613484435210532769964534753084300287011712000000000)), ((174655673218534390317461715562531872619259198457139689191321671427517585303855369255136163415573087196143387553048287202150368754484478887107423/328635954981081022108180164742344355099450630084446210785256634268917640715255057950059831704613484435210532769964534753084300287011712000000000), (-686313514275802530435860351672164470675792563785686947675100313206077441831049590022382069600587265432723190951921607723356456268843264344714073/328635954981081022108180164742344355099450630084446210785256634268917640715255057950059831704613484435210532769964534753084300287011712000000000))],
    ![((3581701952612711478067246831682004621091769070791545665621235179083270137727654372568080536319/6493684239621178352910625948985306589704751779651820752003186168437851421308299726094582400000), (9194479958942815533103119853029694467329418960913264493485364410470980569790254535409126792957/9813377661933349326560701290281157664944049417244294917755759539976909666130205493010592000000)), ((-12061583380634707174094451079423598953506977966389690525954440300683513936204039667593768465281/6493684239621178352910625948985306589704751779651820752003186168437851421308299726094582400000), (4336858016285807616455572714340521423182114499377338509196263438182410285055802816368883752957/9813377661933349326560701290281157664944049417244294917755759539976909666130205493010592000000)), ((-8847209682022223889403691234675872191603125835462039253712863147306777482656431303176950177281/6493684239621178352910625948985306589704751779651820752003186168437851421308299726094582400000), (-19303568771311630911229156693946787391668100546764167947677361293621965100651862216293632375043/9813377661933349326560701290281157664944049417244294917755759539976909666130205493010592000000)), ((6796075651225194762758006676429731382995621201719196937862812332460006591275262736984898824319/6493684239621178352910625948985306589704751779651820752003186168437851421308299726094582400000), (-14445946828654622994581609555257614347520796085228241963388260321333394815917410497253389335043/9813377661933349326560701290281157664944049417244294917755759539976909666130205493010592000000))],
    ![((288965125362016401301085263075204667426807190243770623082177138680292121095609/267930559021270408570364768781884816363009382350594804507801965346624000000000), (-30460587626063287301292612463780138121714926565306990899642784005610419270399/107172223608508163428145907512753926545203752940237921803120786138649600000000)), ((-56129434657379884937544559115862976048748894223795485123871792686159590904391/267930559021270408570364768781884816363009382350594804507801965346624000000000), (141658003489200823164309715001702667909882300656715111516169198533060838329601/107172223608508163428145907512753926545203752940237921803120786138649600000000)), ((-486425912445540161101550377779569991127741962278850741163401749032837734904391/267930559021270408570364768781884816363009382350594804507801965346624000000000), (3620179481442308668857786125275610519659866869688668233749625986480153529601/107172223608508163428145907512753926545203752940237921803120786138649600000000)), ((-141331352426143874862920555588502347652185877811284632957352817666386022904391/267930559021270408570364768781884816363009382350594804507801965346624000000000), (-168498411633821801796744541340207195511937360352333434182062356552191104070399/107172223608508163428145907512753926545203752940237921803120786138649600000000))],
    ![((1016922072341/512000000000), (-2229572263/1280000000)), ((-108965927659/512000000000), (1563067737/1280000000)), ((-1626021927659/512000000000), (-1251652263/1280000000)), ((-500133927659/512000000000), (-5044292263/1280000000))],
    ![((711714700605222398150971772233405347955761165793505251547397116666374623096208033931068763/771936223379328677622080819450173027490337532561373553109018634421437696778006391884800000), (-198861481866240986055391482677233786295247956386733254128550595122266475837507287768235793/143279883774415474000156262480074822776623096549663619417409831947474473942041265248000000)), ((275570734395901695294496109244057587423720459896329194040801588218262324416634422516156763/771936223379328677622080819450173027490337532561373553109018634421437696778006391884800000), (128246492790749541086965264564777034103782573036148789001396051213817748172172920792948207/143279883774415474000156262480074822776623096549663619417409831947474473942041265248000000)), ((-1486759663579105675716714401560687434336720126941286627707087954165879937327554170156841637/771936223379328677622080819450173027490337532561373553109018634421437696778006391884800000), (47293358458204798276876976263534759234990523485588844030559496163494670394919605927828207/143279883774415474000156262480074822776623096549663619417409831947474473942041265248000000)), ((-1050615697369784972860238738571339673804679421044110570200492425717767638647980558741929637/771936223379328677622080819450173027490337532561373553109018634421437696778006391884800000), (-279814616198785728865479770978476061164040005937293199099387150172589553614760602633355793/143279883774415474000156262480074822776623096549663619417409831947474473942041265248000000))]]

/-- Side `k` of square `i`, as a vector. -/
def edge (v : Fin 6 → Fin 4 → Q2) (i : Fin 6) (k : Fin 4) : Q2 := v i (k + 1) - v i k

def IsSquareWithSide (v : Fin 6 → Fin 4 → Q2) (i : Fin 6) (side2 : ℚ) : Prop :=
  ∀ k : Fin 4, dot (edge v i k) (edge v i k) = side2 ∧ dot (edge v i k) (edge v i (k + 1)) = 0

/-- Two squares are parallel iff a side of one is parallel or perpendicular to a side of the
other. -/
def Parallel (v : Fin 6 → Fin 4 → Q2) (i j : Fin 6) : Prop :=
  cr (edge v i 0) (edge v j 0) = 0 ∨ dot (edge v i 0) (edge v j 0) = 0

instance (v : Fin 6 → Fin 4 → Q2) (i j : Fin 6) : Decidable (Parallel v i j) := by
  unfold Parallel; infer_instance

instance (v : Fin 6 → Fin 4 → Q2) (i : Fin 6) (s : ℚ) : Decidable (IsSquareWithSide v i s) := by
  unfold IsSquareWithSide; infer_instance

/-- The rational common points of the boundaries of squares `i` and `j`, one for every pair of
sides that cross. -/
def crossSet (v : Fin 6 → Fin 4 → Q2) (i j : Fin 6) : Finset Q2 :=
  ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
      (fun kl => crosses (v i kl.1) (v i (kl.1 + 1)) (v j kl.2) (v j (kl.2 + 1)) = true)).image
    (fun kl => xpt (v i kl.1) (v i (kl.1 + 1)) (v j kl.2) (v j (kl.2 + 1)))

/-- All points on two boundaries. -/
def allCross (v : Fin 6 → Fin 4 → Q2) : Finset Q2 :=
  ((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun ij => ij.1 < ij.2)).biUnion
    (fun ij => crossSet v ij.1 ij.2)

/-- The squares whose boundary passes through the computed common point `x`: those `i` for which
`x` is a computed common point of `i` and some other square. -/
def curvesThrough (v : Fin 6 → Fin 4 → Q2) (x : Q2) : Finset (Fin 6) :=
  (Finset.univ : Finset (Fin 6)).filter (fun i => ∃ j : Fin 6, j ≠ i ∧ x ∈ crossSet v i j)

/-- The four sets of curves through a point on three curves, as stated in Proposition 6.3. -/
def triplesF : Finset (Finset (Fin 6)) := {{0, 1, 2}, {0, 2, 3}, {1, 2, 5}, {1, 3, 5}}

def AllChecked (v : Fin 6 → Fin 4 → Q2) : Prop :=
  ∀ i j : Fin 6, i ≠ j → ∀ k l : Fin 4, check (v i k) (v i (k + 1)) (v j l) (v j (l + 1)) = true

instance (v : Fin 6 → Fin 4 → Q2) : Decidable (AllChecked v) := by
  unfold AllChecked; infer_instance

def insideB (v : Fin 6 → Fin 4 → Q2) (i : Fin 6) (p : Q2) : Bool :=
  decide (∀ k : Fin 4, 0 < orient (v i k) (v i (k + 1)) p)

def outsideB (v : Fin 6 → Fin 4 → Q2) (i : Fin 6) (p : Q2) : Bool :=
  decide (∃ k : Fin 4, orient (v i k) (v i (k + 1)) p < 0)

/-! ### Witness points for the 64 labels

Entry `n` of the list lies in the interior of `P_i` iff bit `i` of `n` is 1 (bit 0 the least
significant), and in the exterior of `P_i` otherwise. -/

def witF : List Q2 :=
  [((1/5), (9/10)),
   ((173/1000), (43/50)),
   ((-17/10), (1/2)),
   ((13/20), (49/100)),
   ((-44/25), (23/50)),
   ((173/1000), (429/500)),
   ((-87/50), (23/50)),
   ((3/5), (1/2)),
   ((0), (1)),
   ((4/5), (1/20)),
   ((-99/100), (69/100)),
   ((79/100), (7/100)),
   ((77/500), (427/500)),
   ((3/20), (17/20)),
   ((-111/100), (59/100)),
   ((701/1000), (93/500)),
   ((-1), (-2)),
   ((-1), (-19/10)),
   ((-7/5), (-9/5)),
   ((-503/500), (-379/200)),
   ((-513/500), (-379/200)),
   ((61/100), (-39/25)),
   ((-51/50), (-189/100)),
   ((-101/100), (-189/100)),
   ((-7/10), (7/10)),
   ((39/50), (-7/50)),
   ((-763/1000), (67/100)),
   ((387/500), (-33/250)),
   ((19/250), (831/1000)),
   ((773/1000), (-19/125)),
   ((-763/1000), (333/500)),
   ((77/100), (-13/100)),
   ((-9/5), (1/10)),
   ((-181/100), (1/25)),
   ((-224/125), (53/1000)),
   ((-9/5), (6/125)),
   ((-1791/1000), (131/1000)),
   ((221/500), (261/500)),
   ((-89/50), (7/100)),
   ((439/1000), (257/500)),
   ((-1813/1000), (7/200)),
   ((-1807/1000), (1/25)),
   ((-224/125), (13/250)),
   ((-1791/1000), (51/1000)),
   ((91/1000), (207/250)),
   ((1/5), (4/5)),
   ((-443/250), (13/200)),
   ((2/5), (1/2)),
   ((-1809/1000), (1/40)),
   ((-4511/2500), (87/5000)),
   ((-9/5), (0)),
   ((-9/5), (1/100)),
   ((-69/50), (-93/50)),
   ((18/25), (-29/50)),
   ((-1733/1000), (-4/25)),
   ((-173/100), (-3/20)),
   ((-1809/1000), (27/1000)),
   ((-361/200), (39/1000)),
   ((-1779/1000), (29/500)),
   ((-179/100), (1/20)),
   ((-39/100), (63/100)),
   ((-39/100), (313/500)),
   ((-41/100), (313/500)),
   ((-2/5), (3/5))]

def LabelsOK (v : Fin 6 → Fin 4 → Q2) (w : List Q2) : Prop :=
  ∀ n : Fin 64, ∀ i : Fin 6,
    (if n.val.testBit i.val then insideB v i (w.getD n 0) else outsideB v i (w.getD n 0)) = true

instance (v : Fin 6 → Fin 4 → Q2) (w : List Q2) : Decidable (LabelsOK v w) := by
  unfold LabelsOK; infer_instance

/-! ### Exact computations (evaluated by the Lean kernel) -/

theorem ccw : ∀ i : Fin 6, ∀ k : Fin 4, 0 < cr (edge vF i k) (edge vF i (k + 1)) := by
  decide +kernel

/-- Proposition 6.3: the squared sides of `P_0, ..., P_5` are `614773/50000, 830561/125000,
3024153/500000, 211909/50000, 1361497/100000, 2765657/500000`, with four right angles. -/
theorem propF_squares :
    IsSquareWithSide vF 0 (614773 / 50000) ∧ IsSquareWithSide vF 1 (830561 / 125000) ∧
      IsSquareWithSide vF 2 (3024153 / 500000) ∧ IsSquareWithSide vF 3 (211909 / 50000) ∧
      IsSquareWithSide vF 4 (1361497 / 100000) ∧ IsSquareWithSide vF 5 (2765657 / 500000) := by
  decide +kernel

/-- Proposition 6.3: no two of the six squares are parallel. -/
theorem propF_not_parallel : ∀ i j : Fin 6, i ≠ j → ¬ Parallel vF i j := by
  decide +kernel

theorem checked_F : AllChecked vF := by decide +kernel

theorem counts_F :
    (crossSet vF 0 1).card = 4 ∧ (crossSet vF 0 2).card = 4 ∧ (crossSet vF 0 3).card = 4 ∧
    (crossSet vF 0 4).card = 4 ∧ (crossSet vF 0 5).card = 2 ∧ (crossSet vF 1 2).card = 8 ∧
    (crossSet vF 1 3).card = 6 ∧ (crossSet vF 1 4).card = 4 ∧ (crossSet vF 1 5).card = 8 ∧
    (crossSet vF 2 3).card = 6 ∧ (crossSet vF 2 4).card = 4 ∧ (crossSet vF 2 5).card = 2 ∧
    (crossSet vF 3 4).card = 2 ∧ (crossSet vF 3 5).card = 4 ∧ (crossSet vF 4 5).card = 4 := by
  decide +kernel

theorem allCross_F : (allCross vF).card = 58 := by decide +kernel

theorem mult_F : ∀ x ∈ allCross vF,
    (curvesThrough vF x).card = 2 ∨ (curvesThrough vF x).card = 3 := by
  decide +kernel

theorem two_F : ((allCross vF).filter (fun x => (curvesThrough vF x).card = 2)).card = 54 := by
  decide +kernel

theorem three_F : ((allCross vF).filter (fun x => (curvesThrough vF x).card = 3)).card = 4 := by
  decide +kernel

theorem triples_of_F : ∀ x ∈ allCross vF, (curvesThrough vF x).card = 3 →
    curvesThrough vF x ∈ triplesF := by
  decide +kernel

theorem triples_attained_F : ∀ T ∈ triplesF, ∃ x ∈ allCross vF, curvesThrough vF x = T := by
  decide +kernel

theorem noVertex_F : ∀ i j : Fin 6, i ≠ j → ∀ k : Fin 4, vF i k ∉ crossSet vF i j := by
  decide +kernel

theorem labels_F : LabelsOK vF witF := by decide +kernel

/-! ### From the computations to sets in the real plane -/

/-- The embedding of the rational plane in the real plane. -/
def toR (p : Q2) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

theorem toR_injective : Function.Injective toR := by
  intro p q h
  simp only [toR, Prod.mk.injEq, Rat.cast_inj] at h
  exact Prod.ext h.1 h.2

def crR (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

def orR (a b p : ℝ × ℝ) : ℝ := crR (b - a) (p - a)

/-- The closed side `k` of square `i`, in the real plane. -/
def side (v : Fin 6 → Fin 4 → Q2) (i : Fin 6) (k : Fin 4) : Set (ℝ × ℝ) :=
  segment ℝ (toR (v i k)) (toR (v i (k + 1)))

/-- The boundary of square `i`: the union of its four closed sides. -/
def bdry (v : Fin 6 → Fin 4 → Q2) (i : Fin 6) : Set (ℝ × ℝ) := ⋃ k : Fin 4, side v i k

/-- The set of squares whose boundary contains the point `p` of the real plane. -/
def bset (v : Fin 6 → Fin 4 → Q2) (p : ℝ × ℝ) : Set (Fin 6) := {i | p ∈ bdry v i}

/-- Interior of square `i` (vertices counterclockwise), half-plane description. -/
def interiorR (v : Fin 6 → Fin 4 → Q2) (i : Fin 6) : Set (ℝ × ℝ) :=
  {p | ∀ k : Fin 4, 0 < orR (toR (v i k)) (toR (v i (k + 1))) p}

/-- Exterior of square `i` (vertices counterclockwise), half-plane description. -/
def exteriorR (v : Fin 6 → Fin 4 → Q2) (i : Fin 6) : Set (ℝ × ℝ) :=
  {p | ∃ k : Fin 4, orR (toR (v i k)) (toR (v i (k + 1))) p < 0}

lemma orR_toR (a b p : Q2) : orR (toR a) (toR b) (toR p) = ((orient a b p : ℚ) : ℝ) := by
  simp only [orR, crR, orient, cr, toR, Prod.fst_sub, Prod.snd_sub]
  push_cast; ring

lemma crR_toR (a b c d : Q2) :
    crR (toR b - toR a) (toR d - toR c) = ((cr (b - a) (d - c) : ℚ) : ℝ) := by
  simp only [crR, cr, toR, Prod.fst_sub, Prod.snd_sub]
  push_cast; ring

lemma toR_affine (a b : Q2) (t : ℚ) : toR (a + t • (b - a)) = toR a + (t : ℝ) • (toR b - toR a) := by
  simp only [toR, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk]
  push_cast; rfl

lemma orR_affine (a b c d : ℝ × ℝ) (θ : ℝ) :
    orR a b (c + θ • (d - c)) = (1 - θ) * orR a b c + θ * orR a b d := by
  simp only [orR, crR, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  ring

lemma orR_of_mem {a b p : ℝ × ℝ} (h : p ∈ segment ℝ a b) : orR a b p = 0 := by
  rw [segment_eq_image'] at h
  obtain ⟨θ, -, rfl⟩ := h
  simp only [orR, crR, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  ring

/-- If `c` and `d` lie strictly on the same side of the line `ab`, the closed segments `ab` and
`cd` are disjoint. -/
lemma sep_sound {a b c d : ℝ × ℝ} (h : 0 < orR a b c * orR a b d) :
    segment ℝ a b ∩ segment ℝ c d = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hp hq
  have h0 := orR_of_mem hp
  rw [segment_eq_image'] at hq
  obtain ⟨θ, hθ, rfl⟩ := hq
  rw [orR_affine] at h0
  have h1 := hθ.1
  have h2 := hθ.2
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · rcases le_total θ (1 / 2) with hh | hh <;>
      nlinarith [mul_nonneg h1 hd.le, mul_nonneg (sub_nonneg.2 h2) hc.le]
  · rcases le_total θ (1 / 2) with hh | hh <;>
      nlinarith [mul_nonneg h1 (neg_nonneg.2 hd.le), mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 hc.le)]

/-- Two non-parallel lines meet in at most one point. -/
lemma line_unique {a b c d p q : ℝ × ℝ} (hdet : crR (b - a) (d - c) ≠ 0)
    (hp1 : orR a b p = 0) (hp2 : orR c d p = 0) (hq1 : orR a b q = 0) (hq2 : orR c d q = 0) :
    p = q := by
  simp only [orR, crR, Prod.fst_sub, Prod.snd_sub] at hdet hp1 hp2 hq1 hq2
  have e1 : (p.1 - q.1) * ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) = 0 := by
    linear_combination (d.1 - c.1) * hp1 - (d.1 - c.1) * hq1 - (b.1 - a.1) * hp2 + (b.1 - a.1) * hq2
  have e2 : (p.2 - q.2) * ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) = 0 := by
    linear_combination (d.2 - c.2) * hp1 - (d.2 - c.2) * hq1 - (b.2 - a.2) * hp2 + (b.2 - a.2) * hq2
  rcases mul_eq_zero.mp e1 with h1 | h1
  · rcases mul_eq_zero.mp e2 with h2 | h2
    · exact Prod.ext (by linarith) (by linarith)
    · exact absurd h2 hdet
  · exact absurd h1 hdet

/-- The common points of the closed sides `AB` and `CD` in the real plane, as the certificate
`check` describes them. -/
def piece (A B C D : Q2) : Set (ℝ × ℝ) := if crosses A B C D then {toR (xpt A B C D)} else ∅

lemma crosses_sound {A B C D : Q2} (h : crosses A B C D = true) :
    segment ℝ (toR A) (toR B) ∩ segment ℝ (toR C) (toR D) = {toR (xpt A B C D)} := by
  simp only [crosses, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hdet, ht0⟩, ht1⟩, hu0⟩, hu1⟩, hX⟩ := h
  have hmemAB : toR (xpt A B C D) ∈ segment ℝ (toR A) (toR B) := by
    rw [segment_eq_image']
    refine ⟨(tpar A B C D : ℝ), ⟨by exact_mod_cast ht0.le, by exact_mod_cast ht1.le⟩, ?_⟩
    rw [xpt, toR_affine]
  have hmemCD : toR (xpt A B C D) ∈ segment ℝ (toR C) (toR D) := by
    rw [segment_eq_image']
    refine ⟨(upar A B C D : ℝ), ⟨by exact_mod_cast hu0.le, by exact_mod_cast hu1.le⟩, ?_⟩
    rw [hX, toR_affine]
  have hdetR : crR (toR B - toR A) (toR D - toR C) ≠ 0 := by
    rw [crR_toR]; exact_mod_cast hdet
  ext p
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact line_unique hdetR (orR_of_mem h1) (orR_of_mem h2) (orR_of_mem hmemAB)
      (orR_of_mem hmemCD)
  · rintro rfl
    exact ⟨hmemAB, hmemCD⟩

lemma check_sound {A B C D : Q2} (h : check A B C D = true) :
    segment ℝ (toR A) (toR B) ∩ segment ℝ (toR C) (toR D) = piece A B C D := by
  unfold piece
  by_cases hc : crosses A B C D = true
  · simp only [hc, ↓reduceIte]; exact crosses_sound hc
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hs : sep A B C D = true := by
      unfold check at h; simpa [hc] using h
    simp only [sep, Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs with hs | hs
    · apply sep_sound
      rw [orR_toR, orR_toR]; exact_mod_cast hs
    · rw [Set.inter_comm]
      apply sep_sound
      rw [orR_toR, orR_toR]; exact_mod_cast hs

/-- For a family whose certificates all check, the boundaries of squares `i != j` meet exactly in
the image of `crossSet v i j`. -/
theorem bdry_inter (v : Fin 6 → Fin 4 → Q2) (hv : AllChecked v) (i j : Fin 6) (hij : i ≠ j) :
    bdry v i ∩ bdry v j = toR '' (crossSet v i j : Set Q2) := by
  ext p
  simp only [bdry, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image, crossSet, Finset.coe_image,
    Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    have hs := check_sound (hv i j hij k l)
    have hp : p ∈ piece (v i k) (v i (k + 1)) (v j l) (v j (l + 1)) := by
      rw [← hs]; exact ⟨hk, hl⟩
    unfold piece at hp
    split_ifs at hp with hc
    · exact ⟨xpt (v i k) (v i (k + 1)) (v j l) (v j (l + 1)), ⟨(k, l), hc, rfl⟩, hp.symm⟩
    · exact absurd hp (Set.notMem_empty p)
  · rintro ⟨x, ⟨⟨k, l⟩, hc, rfl⟩, rfl⟩
    have hs := crosses_sound hc
    have hm : toR (xpt (v i k) (v i (k + 1)) (v j l) (v j (l + 1))) ∈
        segment ℝ (toR (v i k)) (toR (v i (k + 1))) ∩ segment ℝ (toR (v j l)) (toR (v j (l + 1))) := by
      rw [hs]; rfl
    exact ⟨⟨k, hm.1⟩, ⟨l, hm.2⟩⟩

/-- Every point of `crossSet v i j` is the meeting point of two non-parallel closed sides, at
parameters strictly between 0 and 1 along both (a transversal crossing in the relative
interiors). -/
theorem crossSet_transversal (v : Fin 6 → Fin 4 → Q2) (i j : Fin 6) (x : Q2)
    (hx : x ∈ crossSet v i j) : ∃ k l : Fin 4,
      cr (v i (k + 1) - v i k) (v j (l + 1) - v j l) ≠ 0 ∧
      ∃ t u : ℚ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧
        x = v i k + t • (v i (k + 1) - v i k) ∧ x = v j l + u • (v j (l + 1) - v j l) := by
  simp only [crossSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨⟨k, l⟩, hc, rfl⟩ := hx
  simp only [crosses, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hdet, ht0⟩, ht1⟩, hu0⟩, hu1⟩, hX⟩ := hc
  exact ⟨k, l, hdet, _, _, ht0, ht1, hu0, hu1, rfl, hX⟩

/-- The set of points of the real plane on at least two boundaries is the image of `allCross`. -/
theorem twoBdry_eq (v : Fin 6 → Fin 4 → Q2) (hv : AllChecked v) :
    {p : ℝ × ℝ | ∃ i j : Fin 6, i ≠ j ∧ p ∈ bdry v i ∩ bdry v j} =
      toR '' (allCross v : Set Q2) := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, allCross, Finset.coe_biUnion, Finset.coe_filter,
    Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop, Finset.mem_coe]
  constructor
  · rintro ⟨i, j, hij, hp⟩
    rcases lt_or_gt_of_ne hij with h | h
    · rw [bdry_inter v hv i j hij] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact ⟨x, ⟨(i, j), h, hx⟩, rfl⟩
    · rw [Set.inter_comm, bdry_inter v hv j i hij.symm] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact ⟨x, ⟨(j, i), h, hx⟩, rfl⟩
  · rintro ⟨x, ⟨⟨i, j⟩, h, hx⟩, rfl⟩
    refine ⟨i, j, ne_of_lt h, ?_⟩
    rw [bdry_inter v hv i j (ne_of_lt h)]
    exact ⟨x, hx, rfl⟩

theorem twoBdry_ncard (v : Fin 6 → Fin 4 → Q2) (hv : AllChecked v) :
    {p : ℝ × ℝ | ∃ i j : Fin 6, i ≠ j ∧ p ∈ bdry v i ∩ bdry v j}.ncard = (allCross v).card := by
  rw [twoBdry_eq v hv, Set.ncard_image_of_injective _ toR_injective, Set.ncard_coe_finset]

theorem noVertex_R (v : Fin 6 → Fin 4 → Q2) (hv : AllChecked v)
    (hno : ∀ i j : Fin 6, i ≠ j → ∀ k : Fin 4, v i k ∉ crossSet v i j)
    (i j : Fin 6) (hij : i ≠ j) (k : Fin 4) : toR (v i k) ∉ bdry v j := by
  intro hj
  have hi : toR (v i k) ∈ bdry v i := by
    simp only [bdry, Set.mem_iUnion]
    exact ⟨k, left_mem_segment ℝ _ _⟩
  have h : toR (v i k) ∈ bdry v i ∩ bdry v j := ⟨hi, hj⟩
  rw [bdry_inter v hv i j hij] at h
  obtain ⟨x, hx, hxe⟩ := h
  have := toR_injective hxe
  subst this
  exact hno i j hij k hx

/-- A rational point lies on the boundaries of `i != j` iff it is a computed common point. -/
theorem mem_crossSet_iff (v : Fin 6 → Fin 4 → Q2) (hv : AllChecked v) (i j : Fin 6) (hij : i ≠ j)
    (x : Q2) : toR x ∈ bdry v i ∩ bdry v j ↔ x ∈ crossSet v i j := by
  rw [bdry_inter v hv i j hij]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [← toR_injective hyx]
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- At a computed common point `x`, the boundaries through `toR x` are exactly the squares of
`curvesThrough v x`. -/
theorem curves_R (v : Fin 6 → Fin 4 → Q2) (hv : AllChecked v) (x : Q2) (hx : x ∈ allCross v)
    (i : Fin 6) : toR x ∈ bdry v i ↔ i ∈ curvesThrough v x := by
  simp only [allCross, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨⟨a, b⟩, hab, hxab⟩ := hx
  have hR : toR x ∈ bdry v a ∩ bdry v b := (mem_crossSet_iff v hv a b (ne_of_lt hab) x).2 hxab
  simp only [curvesThrough, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    by_cases hia : i = a
    · rw [hia]
      exact ⟨b, (ne_of_lt hab).symm, hxab⟩
    · exact ⟨a, fun h => hia h.symm, (mem_crossSet_iff v hv i a hia x).1 ⟨hi, hR.1⟩⟩
  · rintro ⟨j, hji, hj⟩
    exact ((mem_crossSet_iff v hv i j (fun h => hji h.symm) x).2 hj).1

/-- At a computed common point, every two of the boundaries through it meet there in a computed
crossing of the two (to which `crossSet_transversal` applies). -/
theorem curves_pairwise (v : Fin 6 → Fin 4 → Q2) (hv : AllChecked v) (x : Q2)
    (hx : x ∈ allCross v) (i j : Fin 6) (hi : i ∈ curvesThrough v x) (hj : j ∈ curvesThrough v x)
    (hij : i ≠ j) : x ∈ crossSet v i j :=
  (mem_crossSet_iff v hv i j hij x).1 ⟨(curves_R v hv x hx i).2 hi, (curves_R v hv x hx j).2 hj⟩

theorem bset_toR (v : Fin 6 → Fin 4 → Q2) (hv : AllChecked v) (x : Q2) (hx : x ∈ allCross v) :
    bset v (toR x) = ↑(curvesThrough v x) := by
  ext i
  simp only [bset, Set.mem_ofPred_eq, Finset.mem_coe]
  exact curves_R v hv x hx i

theorem bset_two (v : Fin 6 → Fin 4 → Q2) (hv : AllChecked v) (p : ℝ × ℝ)
    (h : 1 < (bset v p).ncard) : ∃ x ∈ allCross v, p = toR x := by
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).1 h
  have hp : p ∈ {p : ℝ × ℝ | ∃ i j : Fin 6, i ≠ j ∧ p ∈ bdry v i ∩ bdry v j} := ⟨a, b, hab, ha, hb⟩
  rw [twoBdry_eq v hv] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  exact ⟨x, hx, rfl⟩

/-- For `m >= 2`, the points of the real plane on exactly `m` boundaries are the images of the
computed common points through which exactly `m` boundaries pass. -/
theorem level_eq (v : Fin 6 → Fin 4 → Q2) (hv : AllChecked v) (m : ℕ) (hm : 2 ≤ m) :
    {p : ℝ × ℝ | (bset v p).ncard = m} =
      toR '' (((allCross v).filter (fun x => (curvesThrough v x).card = m) : Finset Q2) : Set Q2) := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := bset_two v hv p (by omega)
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rw [bset_toR v hv x hx, Set.ncard_coe_finset] at h
    exact h
  · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
    rw [bset_toR v hv x hx, Set.ncard_coe_finset]
    exact hc

theorem level_ncard (v : Fin 6 → Fin 4 → Q2) (hv : AllChecked v) (m : ℕ) (hm : 2 ≤ m) :
    {p : ℝ × ℝ | (bset v p).ncard = m}.ncard =
      ((allCross v).filter (fun x => (curvesThrough v x).card = m)).card := by
  rw [level_eq v hv m hm, Set.ncard_image_of_injective _ toR_injective, Set.ncard_coe_finset]

theorem labels_R (v : Fin 6 → Fin 4 → Q2) (w : List Q2) (hw : LabelsOK v w) (n : Fin 64) :
    ∃ p : ℝ × ℝ, ∀ i : Fin 6,
      (n.val.testBit i.val = true → p ∈ interiorR v i) ∧
      (n.val.testBit i.val = false → p ∈ exteriorR v i) := by
  refine ⟨toR (w.getD n 0), fun i => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · have h := hw n i
    simp only [hb, ↓reduceIte] at h
    simp only [insideB, decide_eq_true_eq] at h
    intro k
    rw [orR_toR]; exact_mod_cast h k
  · have h := hw n i
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    simp only [outsideB, decide_eq_true_eq] at h
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by rw [orR_toR]; exact_mod_cast hk⟩

/-! ### Theorem F: the six squares -/

/-- Proposition 6.3 (exact part): the boundaries of the six squares meet pairwise exactly in the
stated finite sets, with 4, 4, 4, 4, 2, 8, 6, 4, 8, 6, 4, 2, 2, 4, 4 points for the pairs 01, 02,
03, 04, 05, 12, 13, 14, 15, 23, 24, 25, 34, 35, 45 (`counts_F`); 58 points lie on two or more
boundaries, 54 on exactly two and 4 on exactly three, none on four or more; the sets of boundaries
through a point on three are exactly {0,1,2}, {0,2,3}, {1,2,5}, {1,3,5}; no vertex lies on another
boundary. -/
theorem propF_crossings :
    (∀ i j : Fin 6, i ≠ j → bdry vF i ∩ bdry vF j = toR '' (crossSet vF i j : Set Q2)) ∧
    {p : ℝ × ℝ | ∃ i j : Fin 6, i ≠ j ∧ p ∈ bdry vF i ∩ bdry vF j}.ncard = 58 ∧
    {p : ℝ × ℝ | (bset vF p).ncard = 2}.ncard = 54 ∧
    {p : ℝ × ℝ | (bset vF p).ncard = 3}.ncard = 4 ∧
    (∀ p : ℝ × ℝ, (bset vF p).ncard ≤ 3) ∧
    (∀ p : ℝ × ℝ, (bset vF p).ncard = 3 → ∃ T ∈ triplesF, bset vF p = ↑T) ∧
    (∀ T ∈ triplesF, ∃ p : ℝ × ℝ, bset vF p = ↑T) ∧
    (∀ i j : Fin 6, i ≠ j → ∀ k : Fin 4, toR (vF i k) ∉ bdry vF j) := by
  refine ⟨bdry_inter vF checked_F, by rw [twoBdry_ncard vF checked_F, allCross_F],
    by rw [level_ncard vF checked_F 2 le_rfl, two_F],
    by rw [level_ncard vF checked_F 3 (by norm_num), three_F], ?_, ?_, ?_,
    noVertex_R vF checked_F noVertex_F⟩
  · intro p
    by_cases h : 1 < (bset vF p).ncard
    · obtain ⟨x, hx, rfl⟩ := bset_two vF checked_F p h
      rw [bset_toR vF checked_F x hx, Set.ncard_coe_finset]
      rcases mult_F x hx with h2 | h3 <;> omega
    · omega
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := bset_two vF checked_F p (by omega)
    rw [bset_toR vF checked_F x hx, Set.ncard_coe_finset] at hp
    exact ⟨curvesThrough vF x, triples_of_F x hx hp, bset_toR vF checked_F x hx⟩
  · intro T hT
    obtain ⟨x, hx, hxT⟩ := triples_attained_F T hT
    exact ⟨toR x, by rw [bset_toR vF checked_F x hx, hxT]⟩

/-- Proposition 6.3: at every common point, every two of the boundaries through it cross there
transversally, in the relative interiors of a side of each. -/
theorem propF_transversal (x : Q2) (hx : x ∈ allCross vF) (i j : Fin 6)
    (hi : toR x ∈ bdry vF i) (hj : toR x ∈ bdry vF j) (hij : i ≠ j) : ∃ k l : Fin 4,
      cr (vF i (k + 1) - vF i k) (vF j (l + 1) - vF j l) ≠ 0 ∧
      ∃ t u : ℚ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧
        x = vF i k + t • (vF i (k + 1) - vF i k) ∧ x = vF j l + u • (vF j (l + 1) - vF j l) :=
  crossSet_transversal vF i j x (curves_pairwise vF checked_F x hx i j
    ((curves_R vF checked_F x hx i).1 hi) ((curves_R vF checked_F x hx j).1 hj) hij)

/-- The arithmetic of the face count after Proposition 6.3: with `n2` and `n3` points on exactly two
and three boundaries and `6 * 4` vertices of squares, the plane graph would have
`n2 + n3 + 24 = 82` vertices, `(4 n2 + 6 n3 + 2 * 24) / 2 = 144` edges, and `144 - 82 + 2 = 64`.
The degrees and Euler's formula themselves are not formalized. -/
theorem propF_count_arith :
    {p : ℝ × ℝ | (bset vF p).ncard = 2}.ncard + {p : ℝ × ℝ | (bset vF p).ncard = 3}.ncard +
        6 * 4 = 82 ∧
    (4 * {p : ℝ × ℝ | (bset vF p).ncard = 2}.ncard +
        6 * {p : ℝ × ℝ | (bset vF p).ncard = 3}.ncard + 2 * (6 * 4)) / 2 = 144 ∧
    144 - 82 + 2 = 64 := by
  rw [propF_crossings.2.2.1, propF_crossings.2.2.2.1]
  norm_num

/-- Theorem F, independence: the six squares form an independent family (in the half-plane
description of interior and exterior). -/
theorem theoremF_independent (n : Fin 64) :
    ∃ p : ℝ × ℝ, ∀ i : Fin 6, (n.val.testBit i.val = true → p ∈ interiorR vF i) ∧
      (n.val.testBit i.val = false → p ∈ exteriorR vF i) :=
  labels_R vF witF labels_F n

/-! ### Connectedness of the union and the count of faces

The union of the boundaries is connected, and the counting step that turns the incidences
and one point of every label into one face for each label, with the plane graph and Euler's formula as
named hypotheses. -/

theorem side_isPreconnected (v : Fin 6 → Fin 4 → Q2) (i : Fin 6) (k : Fin 4) :
    IsPreconnected (side v i k) := (convex_segment _ _).isPreconnected

theorem side_inter_succ (v : Fin 6 → Fin 4 → Q2) (i : Fin 6) (k : Fin 4) :
    (side v i k ∩ side v i (k + 1)).Nonempty :=
  ⟨toR (v i (k + 1)), right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

/-- The boundary of a square (the union of its four closed sides) is connected. -/
theorem bdry_isConnected (v : Fin 6 → Fin 4 → Q2) (i : Fin 6) : IsConnected (bdry v i) := by
  refine ⟨⟨toR (v i 0), Set.mem_iUnion.2 ⟨0, left_mem_segment ℝ _ _⟩⟩, ?_⟩
  have hR : ∀ k : Fin 4, Relation.ReflTransGen
      (fun a b : Fin 4 => (side v i a ∩ side v i b).Nonempty) k (k + 1) :=
    fun k => Relation.ReflTransGen.single (side_inter_succ v i k)
  have h0 : ∀ k : Fin 4, Relation.ReflTransGen
      (fun a b : Fin 4 => (side v i a ∩ side v i b).Nonempty) 0 k := by
    intro k
    fin_cases k
    · exact Relation.ReflTransGen.refl
    · exact hR 0
    · exact (hR 0).trans (hR 1)
    · exact ((hR 0).trans (hR 1)).trans (hR 2)
  have hk0 : ∀ k : Fin 4, Relation.ReflTransGen
      (fun a b : Fin 4 => (side v i a ∩ side v i b).Nonempty) k 0 := by
    intro k
    fin_cases k
    · exact Relation.ReflTransGen.refl
    · exact ((hR 1).trans (hR 2)).trans (hR 3)
    · exact (hR 2).trans (hR 3)
    · exact hR 3
  exact IsPreconnected.iUnion_of_reflTransGen (fun k => side_isPreconnected v i k)
    (fun a b => (hk0 a).trans (h0 b))

/-- If the boundary of square 0 meets every other boundary in a computed common point, the union
of the boundaries is connected. -/
theorem union_bdry_isConnected (v : Fin 6 → Fin 4 → Q2) (hv : AllChecked v)
    (h0 : ∀ i : Fin 6, i ≠ 0 → 0 < (crossSet v 0 i).card) :
    IsConnected (⋃ i : Fin 6, bdry v i) := by
  have hne : (bdry v 0).Nonempty := (bdry_isConnected v 0).nonempty
  refine ⟨hne.mono (Set.subset_iUnion (fun i => bdry v i) 0), ?_⟩
  have hR : ∀ i : Fin 6, (bdry v 0 ∩ bdry v i).Nonempty := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [Set.inter_self]; exact hne
    · rw [bdry_inter v hv 0 i (Ne.symm hi)]
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (h0 i hi)
      exact ⟨toR x, x, Finset.mem_coe.2 hx, rfl⟩
  exact IsPreconnected.iUnion_of_reflTransGen (fun i => (bdry_isConnected v i).isPreconnected)
    (fun i j => Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (by rw [Set.inter_comm]; exact hR i)) (hR j))

theorem meets0_F : ∀ i : Fin 6, i ≠ 0 → 0 < (crossSet vF 0 i).card := by decide +kernel

/-- Proposition 6.3: the union of the six boundaries is connected. -/
theorem propF_union_connected : IsConnected (⋃ i : Fin 6, bdry vF i) :=
  union_bdry_isConnected vF checked_F meets0_F

/-- Theorem F, counting step. Hypotheses that stand for unformalized steps: `Face` is the set of
faces of the plane graph of the six boundaries, with `V` vertices and `E` edges; `hV` and `hE`
say that its vertices are the points on exactly two boundaries (degree 4), the points on exactly
three (degree 6) and the 24 vertices of the squares (degree 2); `heuler` is Euler's formula for
this connected plane graph; `faceOf` and `hlab` say that a point inside exactly the squares of
the label `n` lies in a face whose label is `n`. Conclusion: there are 64 faces and every label is
the label of exactly one face, which is the Venn property by Lemma 3.4. -/
theorem theoremF_venn_counting {Face : Type} [Fintype Face] (lab : Face → Fin 64)
    (faceOf : ℝ × ℝ → Face) (V E : ℕ)
    (hV : V = {p : ℝ × ℝ | (bset vF p).ncard = 2}.ncard +
      {p : ℝ × ℝ | (bset vF p).ncard = 3}.ncard + 6 * 4)
    (hE : 2 * E = 4 * {p : ℝ × ℝ | (bset vF p).ncard = 2}.ncard +
      6 * {p : ℝ × ℝ | (bset vF p).ncard = 3}.ncard + 2 * (6 * 4))
    (heuler : V + Fintype.card Face = E + 2)
    (hlab : ∀ (p : ℝ × ℝ) (n : Fin 64),
      (∀ i : Fin 6, (n.val.testBit i.val = true → p ∈ interiorR vF i) ∧
        (n.val.testBit i.val = false → p ∈ exteriorR vF i)) → lab (faceOf p) = n) :
    Fintype.card Face = 64 ∧ Function.Bijective lab := by
  rw [propF_crossings.2.2.1, propF_crossings.2.2.2.1] at hV hE
  have hF : Fintype.card Face = 64 := by omega
  have hsurj : Function.Surjective lab := fun n => by
    obtain ⟨p, hp⟩ := theoremF_independent n
    exact ⟨faceOf p, hlab p n hp⟩
  exact ⟨hF, (Fintype.bijective_iff_surjective_and_card lab).2
    ⟨hsurj, by rw [hF, Fintype.card_fin]⟩⟩

/-- Remark 6.4, arithmetic: if `k` of the four points on three curves open into triangles, a
connected plane graph with `82 + 2k` vertices and `144 + 3k` edges has `64 + k` faces. -/
theorem remark6_4_faces (k F : ℕ) (heuler : (82 + 2 * k) + F = (144 + 3 * k) + 2) :
    F = 64 + k := by omega

/-- Remark 6.4: with `k > 0` some label is carried by two faces (`heuler` is Euler's formula for
the perturbed graph, a hypothesis). -/
theorem remark6_4_not_venn {Face : Type} [Fintype Face] (lab : Face → Fin 64) (k : ℕ)
    (hk : 0 < k) (heuler : (82 + 2 * k) + Fintype.card Face = (144 + 3 * k) + 2) :
    ¬ Function.Injective lab := by
  intro h
  have h1 := Fintype.card_le_of_injective lab h
  rw [Fintype.card_fin] at h1
  omega

/-- Remark 6.4: a simple Venn diagram of six curves with `V` points on two curves (degree 4) and
`c` further vertices of degree 2 has `V = 62` (`heuler` is Euler's formula for the connected
plane graph with `V + c` vertices and `2V + c` edges, a hypothesis). -/
theorem remark6_4_simple_count {Face : Type} [Fintype Face] (lab : Face → Fin 64)
    (hbij : Function.Bijective lab) (V c : ℕ)
    (heuler : (V + c) + Fintype.card Face = (2 * V + c) + 2) : V = 62 := by
  have h1 := Fintype.card_of_bijective hbij
  rw [Fintype.card_fin] at h1
  omega

end GJ36F

#print axioms GJ36F.ccw
#print axioms GJ36F.propF_squares
#print axioms GJ36F.propF_not_parallel
#print axioms GJ36F.counts_F
#print axioms GJ36F.crossSet_transversal
#print axioms GJ36F.propF_crossings
#print axioms GJ36F.propF_transversal
#print axioms GJ36F.propF_count_arith
#print axioms GJ36F.theoremF_independent
#print axioms GJ36F.propF_union_connected
#print axioms GJ36F.theoremF_venn_counting
#print axioms GJ36F.remark6_4_faces
#print axioms GJ36F.remark6_4_not_venn
#print axioms GJ36F.remark6_4_simple_count
