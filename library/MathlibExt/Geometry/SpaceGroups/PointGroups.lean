/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpaceGroups.Catalogue
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Groups of integer matrices that preserve a frame

`exists_conj_pointGroup`: a group of `3 × 3` integer matrices that maps each vector of one of the
five lists of `frames` to a vector of this list or the opposite of one is conjugate, by an integer
matrix of determinant `1`, to one of the 73 groups of `pointGroupTable`.
-/

@[expose] public section

namespace MathlibExt.Geometry.SpaceGroups

/-! ### Subgroups given by their elements in a finite group -/

/-- The entry in row `i` and column `j` of the table `T`: each member of the list `T` is a row,
packed in one number, whose `j`-th entry is its `j`-th digit in base $64$. The entries of missing
rows are zero. -/
private def mulIdx (T : List ℕ) (i j : ℕ) : ℕ := (T[i]?.getD 0 >>> (6 * j)) % 64

/-- The set of numbers with property `Q` is closed for the multiplication table `T`: for `i` and `j`
less than the number of rows of `T`, any two of the statements `Q i`, `Q j` and `Q (mulIdx T i j)`
imply the third. -/
private structure IsTableClosed (T : List ℕ) (Q : ℕ → Prop) : Prop where
  mul : ∀ i < T.length, ∀ j < T.length, Q i → Q j → Q (mulIdx T i j)
  left : ∀ i < T.length, ∀ j < T.length, Q i → Q (mulIdx T i j) → Q j
  right : ∀ i < T.length, ∀ j < T.length, Q j → Q (mulIdx T i j) → Q i

/-- The set `S` together with the numbers `f j` for all `j ∈ S` less than the length of `T`. Here
and below a finite set of natural numbers is given by the number whose binary digit at place `i` is
$1$ exactly for the members `i` of the set. -/
private def image (T : List ℕ) (f : ℕ → ℕ) (S : ℕ) : ℕ :=
  (List.range T.length).foldl (fun R j ↦ if S.testBit j then R ||| 2 ^ f j else R) S

/-- Starting from the set `Y`, add for each `a` in the list `l`, one after the other, the products
`mulIdx T a j` with `j` in the set, provided that `a` is in the set. -/
private def growYes (T : List ℕ) (l : List ℕ) (Y : ℕ) : ℕ :=
  l.foldl (fun Y a ↦ if Y.testBit a then image T (mulIdx T a) Y else Y) Y

/-- Starting from the set `N`, for each `e` in the list `l`, one after the other, let `a` be the
remainder of `e` modulo $64$. If `a` is in the set `Y`, add to `N` the products `mulIdx T a j` with
`j` in `N` if `e < 64`, and the products `mulIdx T j a` with `j` in `N` otherwise. -/
private def growNo (T : List ℕ) (l : List ℕ) (Y N : ℕ) : ℕ :=
  l.foldl (fun N e ↦ if Y.testBit (e % 64) then
    if e < 64 then image T (mulIdx T e) N else image T (mulIdx T · (e % 64)) N else N) N

/-- Trees of case distinctions. At a node with number `x`, the cases are that `x` belongs to an
unknown set and that it does not; the lists hold the steps for `growYes` and `growNo` in the first
case and for `growNo` in the second. A leaf holds the number of a label. The end `fail` marks a
contradiction. -/
private inductive Tree
  | fail
  | leaf (j : ℕ)
  | node (x : ℕ) (ys ns : List ℕ) (yes : Tree) (ms : List ℕ) (no : Tree)

/-- The check of a tree against a multiplication table `T`, starting from a set `Y` of members and a
set `N` of non-members of an unknown set. At `fail` the sets `Y` and `N` must meet. At a leaf their
union must be the set of all numbers less than the length of `T`, and `ok Y j` must hold for the
label `j`. At a node `x` must be less than the length of `T`, and both subtrees must pass, with `x`
added to `Y` in the first and to `N` in the second, and with the sets enlarged by the steps of the
node. -/
private def verify (T : List ℕ) (ok : ℕ → ℕ → Bool) : Tree → ℕ → ℕ → Bool
  | .fail, Y, N => Y &&& N != 0
  | .leaf j, Y, N => Y ||| N == 2 ^ T.length - 1 && ok Y j
  | .node x ys ns yes ms no, Y, N =>
    decide (x < T.length) &&
    verify T ok yes (growYes T ys (Y ||| 2 ^ x)) (growNo T ns (growYes T ys (Y ||| 2 ^ x)) N) &&
      verify T ok no Y (growNo T ms Y (N ||| 2 ^ x))

section Tree

variable {T : List ℕ} {Q : ℕ → Prop}

/-- If all members of the set `S` have property `Q`, and `x` has it, then all members of `S ∪ {x}`
have it. -/
private theorem forall_testBit_or {Q : ℕ → Prop} {S x : ℕ} (hS : ∀ i, S.testBit i = true → Q i)
    (hx : Q x) : ∀ i, (S ||| 2 ^ x).testBit i = true → Q i := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  rcases hi with hi | hi
  · exact hS i hi
  · rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
    exact hi ▸ hx

/-- If all members of `S` have property `Q`, and `Q j` implies `Q (f j)` for `j` less than the
length of `T`, then all members of `image T f S` have property `Q`. -/
private theorem forall_testBit_image {Q : ℕ → Prop} {f : ℕ → ℕ} {S : ℕ}
    (hS : ∀ i, S.testBit i = true → Q i) (hf : ∀ j < T.length, Q j → Q (f j)) :
    ∀ i, (image T f S).testBit i = true → Q i := by
  unfold image
  suffices ∀ (l : List ℕ) (R : ℕ), (∀ j ∈ l, j < T.length) → (∀ i, R.testBit i = true → Q i) →
      ∀ i, (l.foldl (fun R j ↦ if S.testBit j then R ||| 2 ^ f j else R) R).testBit i = true →
        Q i from this _ S (fun _ ↦ List.mem_range.mp) hS
  intro l
  induction l with
  | nil => exact fun R _ hR ↦ hR
  | cons j l ih =>
    intro R hl hR
    rw [List.forall_mem_cons] at hl
    refine ih _ hl.2 ?_
    beta_reduce
    split
    · next h => exact forall_testBit_or hR (hf j hl.1 (hS j h))
    · exact hR

/-- Let `Q` be closed for `T` and hold only for numbers less than the length of `T`. If all members
of `Y` have property `Q`, so have all members of `growYes T l Y`. -/
private theorem forall_testBit_growYes (hQ : IsTableClosed T Q) (hlt : ∀ i, Q i → i < T.length)
    (l : List ℕ) {Y : ℕ} (hY : ∀ i, Y.testBit i = true → Q i) :
    ∀ i, (growYes T l Y).testBit i = true → Q i := by
  unfold growYes
  induction l generalizing Y with
  | nil => exact hY
  | cons a l ih =>
    refine ih ?_
    beta_reduce
    split
    · next h =>
      have ha := hY a h
      exact forall_testBit_image hY fun j hj hq ↦ hQ.mul a (hlt a ha) j hj ha hq
    · exact hY

/-- Let `Q` be closed for `T` and hold only for numbers less than the length of `T`. If all members
of `Y` have property `Q` and no member of `N` has it, then no member of `growNo T l Y N` has it. -/
private theorem forall_testBit_growNo (hQ : IsTableClosed T Q) (hlt : ∀ i, Q i → i < T.length)
    (l : List ℕ) {Y N : ℕ} (hY : ∀ i, Y.testBit i = true → Q i)
    (hN : ∀ i, N.testBit i = true → ¬Q i) :
    ∀ i, (growNo T l Y N).testBit i = true → ¬Q i := by
  unfold growNo
  induction l generalizing N with
  | nil => exact hN
  | cons e l ih =>
    refine ih ?_
    beta_reduce
    split
    · next h =>
      have ha := hY _ h
      split
      · next he =>
        rw [Nat.mod_eq_of_lt he] at ha
        exact forall_testBit_image hN fun j hj hq h' ↦ hq (hQ.left e (hlt e ha) j hj ha h')
      · exact forall_testBit_image hN fun j hj hq h' ↦ hq (hQ.right j hj _ (hlt _ ha) ha h')
    · exact hN

/-- Let `Q` be closed for `T` and hold only for numbers less than the length of `T`, let all members
of `Y` and no member of `N` have property `Q`, and let a tree pass `verify` for `Y` and `N`. Then
the numbers with property `Q` form a set `Y'` such that `ok Y' j` holds for some `j`. -/
private theorem exists_of_verify (hQ : IsTableClosed T Q) (hlt : ∀ i, Q i → i < T.length)
    {ok : ℕ → ℕ → Bool} (t : Tree) {Y N : ℕ} (hY : ∀ i, Y.testBit i = true → Q i)
    (hN : ∀ i, N.testBit i = true → ¬Q i) (h : verify T ok t Y N = true) :
    ∃ Y' j, ok Y' j = true ∧ ∀ i, Q i ↔ Y'.testBit i = true := by
  induction t generalizing Y N with
  | fail =>
    rw [verify, bne_iff_ne] at h
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true] at hi
    exact (hN i hi.2 (hY i hi.1)).elim
  | leaf j =>
    rw [verify, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨Y, j, h.2, fun i ↦ ⟨fun hq ↦ ?_, hY i⟩⟩
    have hi := congrArg (fun S ↦ S.testBit i) h.1
    beta_reduce at hi
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true (hlt i hq), Nat.testBit_or, Bool.or_eq_true]
      at hi
    exact hi.resolve_right fun hn ↦ hN i hn hq
  | node x ys ns yes ms no ihy ihn =>
    rw [verify, Bool.and_eq_true, Bool.and_eq_true] at h
    by_cases hx : Q x
    · have hY' := forall_testBit_growYes hQ hlt ys (forall_testBit_or hY hx)
      exact ihy hY' (forall_testBit_growNo hQ hlt ns hY' hN) h.1.2
    · exact ihn hY (forall_testBit_growNo hQ hlt ms hY (forall_testBit_or hN hx)) h.2

end Tree

/-! ### Multiplication tables -/

/-- The check of a multiplication table `T` with a list `gs` of generators: every number `i` less
than the length of `T` is zero or a product `g l` with `g` in `gs` and `l < i`, such that `i j = g
(l j)` for all `j` less than the length of `T`. Products are taken in `T`. -/
private def tableOK (T : List ℕ) (gs : List ℕ) : Bool :=
  (List.range T.length).all fun i ↦ i == 0 || gs.any fun g ↦ (List.range i).any fun l ↦
    mulIdx T g l == i && (List.range T.length).all fun j ↦
      mulIdx T i j == mulIdx T g (mulIdx T l j)

/-- The check of a list `E` of matrices for a multiplication table `T` with a list `gs` of
generators: `E` is as long as `T`; its first matrix is the identity; the members of `gs` are less
than the length of `T`; row `0` of `T` is the identity map; and for `g` in `gs` and every `j` less
than the length of `T`, the matrix at place `mulIdx T g j` is the product of the matrices at places
`g` and `j`. -/
private def elementsOK (T : List ℕ) (gs : List ℕ) (E : List IntMat) : Bool :=
  E.length == T.length && E[0]? == some oneMat && gs.all (fun g ↦ decide (g < T.length)) &&
    ((List.range T.length).all fun j ↦ mulIdx T 0 j == j) &&
    gs.all fun g ↦ (List.range T.length).all fun j ↦
      E[mulIdx T g j]? == some (mulMat (E[g]?.getD oneMat) (E[j]?.getD oneMat))

/-- If `T` passes `tableOK` and `E` passes `elementsOK`, the product of the matrices at places `i`
and `j` of `E` is the matrix at place `mulIdx T i j`. -/
private theorem getElem?_mulIdx {T gs : List ℕ} {E : List IntMat} (hT : tableOK T gs = true)
    (hE : elementsOK T gs E = true) (i : ℕ) {j : ℕ} {a b : IntMat} (ha : E[i]? = some a)
    (hb : E[j]? = some b) : E[mulIdx T i j]? = some (mulMat a b) := by
  simp only [elementsOK, Bool.and_eq_true, beq_iff_eq] at hE
  obtain ⟨⟨⟨⟨hlen, h1⟩, hgs⟩, h0⟩, hg⟩ := hE
  have lt {i : ℕ} {a : IntMat} (h : E[i]? = some a) : i < T.length :=
    hlen ▸ (List.getElem?_eq_some_iff.mp h).1
  have hj := lt hb
  induction i using Nat.strongRecOn generalizing a with
  | ind i ih =>
    have hi := lt ha
    have h := List.all_eq_true.mp hT i (List.mem_range.mpr hi)
    rw [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · rw [h1, Option.some_inj] at ha
      rw [beq_iff_eq.mp (List.all_eq_true.mp h0 j (List.mem_range.mpr hj)), ← ha, oneMat_mulMat, hb]
    · obtain ⟨g, hgm, h⟩ := List.any_eq_true.mp h
      obtain ⟨l, hl, h⟩ := List.any_eq_true.mp h
      rw [Bool.and_eq_true, beq_iff_eq] at h
      have hl := List.mem_range.mp hl
      have hT' := beq_iff_eq.mp (List.all_eq_true.mp h.2 j (List.mem_range.mpr hj))
      have hEl : E[l]? = some E[l] := List.getElem?_eq_getElem (by omega)
      have hgl := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hg g hgm) l
        (List.mem_range.mpr (hl.trans hi)))
      rw [h.1, ha, Option.some_inj, hEl, Option.getD_some] at hgl
      have hc := ih l hl hEl
      have hgc := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hg g hgm) _
        (List.mem_range.mpr (lt hc)))
      rw [hT', hgc, hc, Option.getD_some, hgl, mulMat_assoc]

/-! ### Comparison with the catalogue -/

/-- The check of a label `e = (k, c, t₀, t₁, t₂)` for a set `Y` of places in a list `E` of matrices.
Let `m` be the matrix with code `c` (for `balancedMat 5`). Then `k < 73`, `m` has determinant $1$,
`Y` has as many members less than the length of `E` as the `k`-th entry of `pointGroupTable` has
matrices, and for `s = 0, 1, 2` the place `t_s` is in `Y` and its matrix `a` satisfies `m a = g m`,
where `g` is `generator k s`. -/
private def conjOK (E : List IntMat) (Y : ℕ) (e : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let m := balancedMat 5 e.2.1
  decide (e.1 < 73) && detMat m == 1 &&
    ((List.range E.length).filter Y.testBit).length == (pointGroup e.1).length &&
    [(0, e.2.2.1), (1, e.2.2.2.1), (2, e.2.2.2.2)].all fun p ↦ Y.testBit p.2 &&
      match E[p.2]? with
      | some a => mulMat m a == mulMat (generator e.1 p.1) m
      | none => false

/-- Let a label pass `conjOK` for `E` and `Y`, and let `P` be a property of integer matrices that
holds for the identity matrix, is closed under products, and holds exactly for the matrices of `E`
at the places in `Y`. Then for some `k < 73` and some integer matrix $m$ of determinant $1$, the
matrices $a$ with property `P` and the matrices $b$ of the `k`-th entry of `pointGroupTable`
correspond to each other by $m a = b m$. -/
private theorem exists_conj_of_conjOK {E : List IntMat} {Y : ℕ} {e : ℕ × ℕ × ℕ × ℕ × ℕ}
    (h : conjOK E Y e = true) {P : IntMat → Prop} (hone : P oneMat)
    (hmul : ∀ a b, P a → P b → P (mulMat a b))
    (hPY : ∀ a, P a ↔ ∃ i, Y.testBit i = true ∧ E[i]? = some a) :
    ∃ k < 73, ∃ m, detMat m = 1 ∧ (∀ a, P a → ∃ b ∈ pointGroup k, mulMat m a = mulMat b m) ∧
      ∀ b ∈ pointGroup k, ∃ a, P a ∧ mulMat m a = mulMat b m := by
  simp only [conjOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, hdet⟩, hlen⟩, hgen⟩ := h
  generalize balancedMat 5 e.2.1 = m at hdet hgen
  have hgen' (s : ℕ) (hs : s < 3) : ∃ a, P a ∧ mulMat m a = mulMat (generator e.1 s) m := by
    have aux (p : ℕ × ℕ) (hp : p ∈ [(0, e.2.2.1), (1, e.2.2.2.1), (2, e.2.2.2.2)]) :
        ∃ a, P a ∧ mulMat m a = mulMat (generator e.1 p.1) m := by
      have h := List.all_eq_true.mp hgen p hp
      rw [Bool.and_eq_true] at h
      cases ha : E[p.2]? with
      | none => simp [ha] at h
      | some a => exact ⟨a, (hPY a).mpr ⟨_, h.1, ha⟩, by simpa [ha] using h.2⟩
    interval_cases s
    · exact aux (0, e.2.2.1) (by simp)
    · exact aux (1, e.2.2.2.1) (by simp)
    · exact aux (2, e.2.2.2.2) (by simp)
  generalize e.1 = k at hk hlen hgen'
  have hback (b : IntMat) (hb : b ∈ pointGroup k) : ∃ a, P a ∧ mulMat m a = mulMat b m := by
    obtain ⟨w, hw, rfl⟩ := exists_wordMat_eq hk hb
    clear hb
    induction w with
    | nil => exact ⟨oneMat, hone, by rw [wordMat, mulMat_oneMat, oneMat_mulMat]⟩
    | cons s w ih =>
      rw [List.forall_mem_cons] at hw
      obtain ⟨a, ha, he⟩ := hgen' s hw.1
      obtain ⟨b, hb, hf⟩ := ih hw.2
      exact ⟨mulMat a b, hmul a b ha hb, by
        rw [wordMat, ← mulMat_assoc, he, mulMat_assoc, hf, mulMat_assoc]⟩
  refine ⟨k, hk, m, hdet, fun a ha ↦ ?_, hback⟩
  let A : List IntMat := ((List.range E.length).filter Y.testBit).map fun i ↦ E[i]?.getD oneMat
  have hA (a : IntMat) (ha : P a) : a ∈ A := by
    obtain ⟨i, hi, hE⟩ := (hPY a).mp ha
    exact List.mem_map.mpr ⟨i, List.mem_filter.mpr
      ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp hE).1, hi⟩, by rw [hE, Option.getD_some]⟩
  refine exists_mem_of_length_le (L := pointGroup k) (L' := A)
    (R := fun b a ↦ mulMat m a = mulMat b m) (nodup_pointGroup hk) ?_ ?_ ?_ a (hA a ha)
  · rw [List.length_map, hlen]
  · intro b hb
    obtain ⟨a, ha, he⟩ := hback b hb
    exact ⟨a, hA a ha, he⟩
  · exact fun b _ b' _ a h h' ↦ mulMat_right_cancel hdet (h.symm.trans h')

/-! ### The tables -/

/-- The multiplication table of the 48 matrices of `primitiveElements`, which is also that of
`bodyCentredElements` and of `faceCentredElements`, each in the order of its list. It is packed as
described in `mulIdx`. -/
private def cubicTable : List ℕ :=
  [370893620502133650990156577101181578910897003366124777934939121089380728434643182559296,
    338947485282052924780029292738371832372836448234768567728494654706528658703208727199745,
    311573300022596762681767216343472500638195112594668220826472372550779527037857828720834,
    347704935999399775314062353703043809607613264425818594513833489694401787064832741900419,
    249035815641119820485114433471570934640867545294187562713341530633687750360168569803140,
    218945843918794047710700303734888689445116377470534104208210228256232990262126433313221,
    285040373085362816879304849935246560257508321360885515250728117913475175920489898500358,
    183593873213461450923046495378168513795649473683207230571004416683293334037452198572359,
    319467319648148821062340614653043494396285946097233885897421029597067313998252947342024,
    149876870587625184834682711158649468059671061535663436224321766350978800028383997121289,
    289856820299665971412023096916166426384066640269410765501962606795992131260107957015370,
    355113288372947489606184844732306831085146594875419133171294332703442115528166946464267,
    120451320005609633897827071195942241342035087903871048372160218346651236593702941061708,
    259853324437700315986183848494188144708814377377291167428496856864242724123267164373645,
    265685155394411158335283319473304263940880520313826231950975832392344558507441987884174,
    94859788738471916403918090411814259964738809810143962725370788929246946855648115631311,
    228695145632423125102771676235760415533338304318120046765077330695155836024052775212304,
    236693626401752637111386145407637733350174133064948121363845482086178352193809229391185,
    299739425595095581996886735875872995393346773231108163623004896608232743199299613619090,
    72804735778591682840704871905955796929250035976043065929225582027901009113508398367699,
    191487892839014041499314266590433184385163298797160829556100588964144578653929820525588,
    198795904355596944824407389866288519983587980564539456614048001239915929843172468466773,
    328837342034256828958423903687813190756690574477706130885180092472464504729556072937174,
    55655646109173731690304688837774985242389545268615268835054963579479479664578773694231,
    158013842410300172474921721250394004239717783262174936046042931703464247029599240304472,
    166421304634547694857334065403511845057275359866099332345521195218259793866131712890777,
    307739773859463545136055195269648543581254572287628236522351562867058853720475161593818,
    362999719447687424524057561889735083057124978932920299623226051696020551959334665328027,
    40735430645939031262278959372007169754014521412931544958216886183208063990782974133724,
    128391019149459186520889927604856882445463412653507527399835779790089669852958668789277,
    136252817077060819316564626600095482390052663713152762481994302373992711901180668040798,
    275671984676802854669606859563200159904931058873019034030822065028805174807141289731743,
    32841351733819468917233260533488356447000100264346190158125309662036503269605447219488,
    103147731273062308834223875898265107684492532160605689393087939014331857947505247205729,
    112553506039744512863433537590244013582959913286678317074965152562699849404057317951906,
    240898958235524215037735216237800166565884802600836130936679459274503141174423679822307,
    47761626483621562760252540263652275819741154791565978229565128609524897654165599696932,
    80698755404143941295383733724960496210496628321091384324045160410227107739923317114981,
    142978344393135724498451699042045916916050247154279321271491343626771600135380565018790,
    207175650576601997309109905940604406787073019317012505385190513762050695315150283860199,
    16554453725840342553431685816605484421822797627147454778669600026329480031250026527528,
    64838535991430295186213133863246142336017384125686778142715144993500925770580021660521,
    171080323244912439562065767574532856792209291431060549401511665663759110741086347647914,
    8029338445200928984936199610751010141472152575167792916509976565076037117378069982187,
    23948517347383360060562175504135050493725994103411211143867009417010352989924741900844,
    87483539542637686009937474171964530848816216047998671267177300790893345880228297472621,
    214115612805111404057937287703122509518812940669247662189723490429259325623295031724718,
    513146584009313238831425208171175677970706106504056512598601141716626927094701390575]

/-- A tree of case distinctions with 98 leaves, for the check `verify` with the table `cubicTable`.
-/
private def cubicTree : Tree :=
  .node 26 [26, 17, 5] [] (.node 1 [1, 2, 4, 14] [] (.leaf 0) [2, 5, 66, 69, 5] (.node 6 [6, 25, 2]
    [6] (.leaf 1) [2, 5, 66, 69, 5] (.node 28 [28] [] (.leaf 2) [2, 5, 5] (.leaf 3)))) [] (.node 2
    [2, 5, 2] [] .fail [] (.node 20 [20, 44, 10] [10, 20, 84, 20] (.node 3 [3] [] .fail
    [10, 20, 84, 20, 84] (.node 1 [1] [] (.leaf 4) [10, 20, 20] (.leaf 5))) [] (.node 25
    [25, 32, 10] [] .fail [] (.node 6 [6, 12, 6] [6, 10, 6] (.node 1 [1, 3] [] .fail
    [6, 10, 70, 6, 70] (.node 15 [15] [] (.leaf 6) [6, 10, 6] (.leaf 7))) [] (.node 22 [22, 29, 10]
    [] .fail [] (.node 23 [23, 46, 10] [10, 19] (.node 3 [3] [] .fail [10, 19, 83, 19, 83] (.node 1
    [1] [] (.leaf 8) [10, 19, 19] (.leaf 9))) [] (.node 19 [19, 35, 10] [] .fail [] (.node 8 [8, 8]
    [8] (.node 5 [5, 24, 35, 1] [5] (.leaf 10) [8, 33, 72, 97] (.node 1 [1] [] (.node 10 [10] []
    (.leaf 11) [1, 8, 14] (.leaf 12)) [8, 33] (.node 10 [10] [10] (.leaf 13) [8, 33] (.node 13 [13]
    [] (.leaf 14) [8, 33] (.leaf 15))))) [] (.node 18 [18, 18] [] .fail [] (.node 24 [24, 14]
    [7, 14, 71] (.node 16 [16] [] (.node 4 [4] [] (.leaf 16) [7, 14, 16] (.leaf 17)) [7, 14] (.node
    11 [11] [11] (.leaf 18) [7, 14] (.node 4 [4] [] (.leaf 19) [7, 14] (.leaf 20)))) [] (.node 7
    [7, 7] [] .fail [] (.node 21 [21, 11] [9, 11] (.node 14 [14] [] (.node 3 [3] [] (.leaf 21)
    [9, 11, 14] (.leaf 22)) [9, 11] (.node 15 [15] [15] (.leaf 23) [9, 11] (.node 3 [3] [] (.leaf
    24) [9, 11] (.leaf 25)))) [] (.node 9 [9, 9] [] .fail [] (.node 3 [3, 3] [3] (.node 4 [4, 14, 3]
    [4] (.leaf 26) [3, 11, 67, 75] (.node 14 [14] [14] (.leaf 27) [3, 11] (.node 40 [40] [] (.leaf
    28) [3, 11] (.leaf 29)))) [] (.node 27 [27, 11] [] .fail [] (.node 45 [45, 33] [34, 33, 98]
    (.node 1 [1] [1] (.leaf 30) [33, 34] (.node 11 [11] [] (.leaf 31) [33, 34] (.leaf 32))) []
    (.node 34 [34, 33] [] .fail [] (.node 31 [31, 14] [4, 14] (.node 11 [11] [11] (.leaf 33) [4, 14]
    (.node 36 [36] [] (.leaf 34) [4, 14] (.leaf 35))) [] (.node 4 [4, 4] [] .fail [] (.node 32 [32]
    [32] (.node 5 [5, 12, 5] [5] (.leaf 36) [32, 96, 32, 96] (.node 1 [1] [1] (.leaf 37) [32, 32]
    (.node 13 [13] [] (.leaf 38) [32, 32] (.leaf 39)))) [] (.node 44 [44] [] .fail [] (.node 5 [5]
    [5, 69, 5] (.node 28 [28] [28] (.leaf 40) [5, 5] (.node 37 [37] [] (.leaf 41) [5, 5] (.leaf
    42))) [] (.node 17 [17] [] .fail [] (.node 12 [12] [12, 12] (.node 36 [36] [36] (.leaf 43)
    [12, 12] (.node 15 [15] [] (.leaf 44) [12, 12] (.leaf 45))) [] (.node 29 [29] [] .fail [] (.node
    35 [35] [35] (.node 13 [13] [13] (.leaf 46) [35, 35] (.node 1 [1] [] (.leaf 47) [35, 35] (.leaf
    48))) [] (.node 46 [46] [] .fail [] (.node 28 [] [28] (.node 36 [28] [] (.node 10 [10] [] (.leaf
    49) [28, 36] (.leaf 50)) [28] (.node 10 [10] [10] (.leaf 51) [28] (.node 14 [14] [] (.leaf 52)
    [28] (.leaf 53)))) [] (.node 38 [] [38] (.node 14 [14] [14] (.node 10 [10] [] (.leaf 54)
    [14, 38] (.leaf 55)) [38] (.node 10 [10] [10] (.node 15 [15] [] (.leaf 56) [10, 11] (.leaf 57))
    [38] (.node 30 [30] [30] (.leaf 58) [38] (.node 15 [15] [15] (.leaf 59) [38] (.node 33 [33] []
    (.leaf 60) [38] (.leaf 61)))))) [] (.node 33 [] [33] (.node 11 [11] [11] (.leaf 62) [33] (.node
    10 [10] [] (.node 1 [1] [] (.leaf 63) [10, 33] (.leaf 64)) [33] (.node 1 [1] [1] (.leaf 65) [33]
    (.node 13 [13] [] (.leaf 66) [33] (.leaf 67))))) [] (.node 1 [] [1] (.node 43 [1] [43] (.leaf
    68) [1] (.node 10 [1] [] (.leaf 69) [1] (.leaf 70))) [] (.node 30 [] [30] (.node 11 [11] [11]
    (.leaf 71) [30] (.node 10 [10] [] (.leaf 72) [30] (.leaf 73))) [] (.node 42 [] [42] (.node 10
    [10] [10] (.leaf 74) [42] (.node 11 [11] [] (.leaf 75) [42] (.leaf 76))) [] (.node 43 [] [43]
    (.node 11 [11] [11] (.leaf 77) [43] (.node 13 [13] [] (.leaf 78) [43] (.leaf 79))) [] (.node 37
    [] [37] (.node 10 [10] [] (.leaf 80) [37] (.leaf 81)) [] (.node 11 [] [11] (.leaf 82) [] (.node
    16 [] [16] (.node 39 [16] [39] (.leaf 83) [16] (.node 10 [10] [] (.leaf 84) [16] (.leaf 85))) []
    (.node 13 [] [13] (.leaf 86) [] (.node 39 [] [39] (.node 14 [14] [] (.leaf 87) [39] (.leaf 88))
    [] (.node 10 [] [10] (.node 14 [10] [] (.leaf 89) [10] (.leaf 90)) [] (.node 14 [] [14] (.leaf
    91) [] (.node 40 [] [40] (.leaf 92) [] (.node 15 [] [15] (.leaf 93) [] (.node 41 [] [41] (.leaf
    94) [] (.node 36 [] [36] (.leaf 95) [] (.node 47 [] [] (.leaf 96) [] (.leaf
    97)))))))))))))))))))))))))))))))))))))))))))))))

/-- The 48 integer matrices of determinant $1$ or $-1$ that map each vector of the first list of
`frames` to a vector of this list or the opposite of one, coded by `balancedMat 3`. `frames_ok`
checks that the list contains all of them. -/
private def primitiveElements : List IntMat :=
  [6643, 2431, 1704, 6618, 1548, 4437, 2250, 1629, 4619, 13179, 13286, 6725,
  1947, 4862, 13205, 13182, 900, 1221, 2675, 1950, 4410, 13155, 978, 4446, 909,
  1218, 2232, 6594, 1638, 4419, 13152, 828, 2259, 13285, 2674, 2223, 1557, 4861,
  13204, 819, 6621, 6724, 6591, 6644, 1707, 4618, 975, 2432].map (balancedMat 3)

/-- The labels, in the sense of `conjOK`, of the leaves of `cubicTree` for `primitiveElements`. -/
private def primitiveLabels : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(70, 391251, 18, 19, 0), (67, 391251, 11, 19, 0), (54, 18150, 30, 26, 0), (39, 18150, 26, 0, 0),
    (54, 313025, 16, 25, 0), (39, 313025, 25, 0, 0), (54, 63150, 15, 6, 0), (39, 63150, 6, 0, 0),
    (54, 391251, 13, 19, 0), (39, 391251, 19, 0, 0), (63, 391251, 18, 40, 0),
    (61, 391251, 10, 11, 18), (46, 391251, 11, 18, 0), (52, 63150, 10, 18, 0),
    (47, 63150, 38, 18, 0), (34, 63150, 18, 0, 0), (61, 78275, 10, 33, 7), (47, 18755, 38, 7, 0),
    (46, 78275, 33, 7, 0), (52, 18755, 10, 7, 0), (34, 18755, 7, 0, 0), (61, 63150, 10, 33, 9),
    (46, 63150, 33, 9, 0), (47, 391251, 43, 21, 0), (52, 391251, 10, 21, 0), (34, 391251, 21, 0, 0),
    (7, 391251, 13, 27, 0), (5, 63150, 33, 3, 0), (50, 391251, 43, 27, 0), (1, 391251, 27, 0, 0),
    (50, 63150, 38, 34, 0), (5, 391251, 11, 34, 0), (1, 63150, 34, 0, 0), (5, 78275, 33, 4, 0),
    (50, 18755, 38, 4, 0), (1, 18755, 4, 0, 0), (19, 391251, 11, 17, 0), (36, 63150, 1, 32, 0),
    (17, 313025, 16, 32, 0), (11, 63150, 32, 0, 0), (17, 18150, 30, 17, 0), (36, 391251, 40, 17, 0),
    (11, 391251, 17, 0, 0), (36, 78275, 37, 12, 0), (17, 63150, 15, 12, 0), (11, 78275, 12, 0, 0),
    (17, 391251, 13, 35, 0), (36, 18150, 1, 35, 0), (11, 18150, 35, 0, 0), (43, 18755, 10, 14, 28),
    (29, 78275, 28, 41, 0), (33, 78275, 10, 28, 0), (13, 18755, 14, 28, 0), (10, 78275, 28, 0, 0),
    (42, 391251, 10, 11, 14), (27, 18755, 14, 38, 0), (43, 391251, 10, 11, 15),
    (32, 391251, 10, 11, 0), (29, 18150, 30, 38, 0), (29, 63150, 15, 38, 0), (27, 63150, 33, 38, 0),
    (24, 63150, 38, 0, 0), (12, 391251, 11, 14, 0), (43, 63150, 10, 33, 47), (32, 63150, 10, 33, 0),
    (28, 63150, 33, 1, 0), (13, 63150, 33, 47, 0), (9, 63150, 33, 0, 0), (29, 315626, 47, 43, 0),
    (33, 391251, 10, 13, 0), (25, 63150, 1, 0, 0), (13, 391251, 11, 15, 0), (33, 18150, 10, 30, 0),
    (10, 18150, 30, 0, 0), (33, 63150, 10, 15, 0), (28, 391251, 11, 40, 0), (25, 391130, 42, 0, 0),
    (27, 391251, 11, 43, 0), (29, 391251, 13, 43, 0), (24, 391251, 43, 0, 0),
    (33, 315626, 10, 47, 0), (25, 78275, 37, 0, 0), (9, 391251, 11, 0, 0), (29, 313025, 16, 41, 0),
    (33, 313025, 10, 16, 0), (10, 313025, 16, 0, 0), (10, 391251, 13, 0, 0), (28, 18755, 14, 36, 0),
    (25, 75005, 39, 0, 0), (32, 18755, 10, 14, 0), (26, 391251, 10, 0, 0), (9, 18755, 14, 0, 0),
    (25, 391251, 40, 0, 0), (10, 63150, 15, 0, 0), (24, 78275, 41, 0, 0), (25, 18755, 36, 0, 0),
    (10, 315626, 47, 0, 0), (8, 391251, 0, 0, 0)]

/-- The 48 integer matrices of determinant $1$ or $-1$ that map each vector of the third list of
`frames` to a vector of this list or the opposite of one, coded by `balancedMat 3`. `frames_ok`
checks that the list contains all of them. -/
private def bodyCentredElements : List IntMat :=
  [6643, 7237, 916, 1240, 1110, 18324, 1218, 18297, 18474, 2880, 13286, 18285,
  2259, 13502, 2444, 13152, 4862, 1553, 2255, 13503, 4754, 1715, 4410, 13174,
  2139, 10694, 10377, 4761, 13309, 1707, 10370, 10242, 2863, 2151, 10695, 6629,
  2431, 1557, 10236, 6656, 18307, 4885, 6621, 1116, 18469, 4426, 7242, 900].map (balancedMat 3)

/-- The labels, in the sense of `conjOK`, of the leaves of `cubicTree` for `bodyCentredElements`. -/
private def bodyCentredLabels : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(71, 391251, 20, 18, 0), (68, 391251, 20, 35, 0), (54, 66400, 28, 26, 0), (39, 66400, 26, 0, 0),
    (54, 18781, 13, 25, 0), (39, 18781, 25, 0, 0), (54, 313025, 47, 6, 0), (39, 313025, 6, 0, 0),
    (54, 486900, 15, 23, 0), (39, 486900, 23, 0, 0), (64, 391251, 35, 18, 0),
    (62, 1641225, 47, 10, 8), (49, 453271, 14, 8, 0), (53, 453271, 10, 8, 0),
    (48, 1641225, 47, 8, 0), (35, 453271, 8, 0, 0), (62, 140775, 28, 10, 24),
    (48, 140775, 28, 24, 0), (49, 1580751, 33, 7, 0), (53, 1580751, 10, 7, 0),
    (35, 1580751, 7, 0, 0), (62, 21275, 15, 10, 9), (49, 16851, 33, 21, 0), (48, 21275, 15, 9, 0),
    (53, 16851, 10, 21, 0), (35, 16851, 21, 0, 0), (22, 391251, 13, 27, 0), (18, 21275, 15, 3, 0),
    (51, 21275, 40, 3, 0), (16, 21275, 3, 0, 0), (51, 1641225, 1, 45, 0), (18, 1641225, 47, 45, 0),
    (16, 1641225, 45, 0, 0), (18, 140775, 28, 31, 0), (51, 140775, 36, 31, 0),
    (16, 140775, 31, 0, 0), (20, 391251, 35, 14, 0), (36, 315671, 40, 32, 0),
    (17, 18781, 13, 32, 0), (11, 315671, 32, 0, 0), (17, 66400, 28, 17, 0), (36, 83900, 40, 17, 0),
    (11, 83900, 17, 0, 0), (36, 63150, 36, 12, 0), (17, 313025, 47, 12, 0), (11, 63150, 12, 0, 0),
    (17, 486900, 15, 46, 0), (36, 719275, 1, 46, 0), (11, 719275, 46, 0, 0),
    (45, 1562630, 28, 10, 36), (31, 1562630, 28, 36, 0), (33, 531400, 10, 28, 0),
    (15, 1562630, 28, 14, 0), (10, 531400, 28, 0, 0), (44, 453775, 14, 43, 10),
    (30, 453775, 14, 43, 0), (45, 78725, 30, 10, 42), (33, 453775, 10, 11, 0),
    (31, 78725, 30, 42, 0), (31, 19880, 15, 40, 0), (30, 143225, 33, 41, 0), (25, 469255, 38, 0, 0),
    (14, 453775, 14, 11, 0), (45, 391251, 13, 10, 37), (33, 81400, 10, 33, 0),
    (31, 143245, 33, 37, 0), (15, 391251, 13, 33, 0), (10, 81400, 33, 0, 0), (31, 543755, 47, 1, 0),
    (33, 1893751, 10, 13, 0), (25, 531400, 1, 0, 0), (15, 78725, 30, 11, 0),
    (33, 316376, 10, 30, 0), (10, 316376, 30, 0, 0), (33, 18150, 10, 15, 0), (31, 80780, 11, 42, 0),
    (25, 391251, 42, 0, 0), (30, 80775, 11, 41, 0), (31, 391251, 13, 37, 0), (25, 75630, 43, 0, 0),
    (33, 313025, 10, 47, 0), (25, 18755, 37, 0, 0), (10, 453775, 11, 0, 0), (31, 471400, 16, 41, 0),
    (33, 391251, 10, 16, 0), (10, 391251, 16, 0, 0), (10, 1893751, 13, 0, 0),
    (31, 469880, 14, 36, 0), (25, 543755, 39, 0, 0), (33, 315651, 10, 14, 0),
    (26, 391251, 10, 0, 0), (10, 315651, 14, 0, 0), (25, 83900, 40, 0, 0), (10, 18150, 15, 0, 0),
    (25, 78280, 41, 0, 0), (25, 63150, 36, 0, 0), (10, 313025, 47, 0, 0), (8, 391251, 0, 0, 0)]

/-- The 48 integer matrices of determinant $1$ or $-1$ that map each vector of the fifth list of
`frames` to a vector of this list or the opposite of one, coded by `balancedMat 3`. `frames_ok`
checks that the list contains all of them. -/
private def faceCentredElements : List IntMat :=
  [6643, 6730, 1423, 1110, 5641, 14004, 5406, 14065, 2678, 18297, 13286, 2444,
  18271, 13208, 4862, 18285, 3944, 1847, 4628, 18259, 4176, 2139, 10271, 13989,
  3956, 1841, 8217, 10242, 14041, 4161, 2151, 8168, 5409, 13309, 4624, 8214,
  5617, 13222, 4885, 8156, 1116, 2431, 10236, 6656, 1411, 2692, 10265, 6734].map (balancedMat 3)

/-- The labels, in the sense of `conjOK`, of the leaves of `cubicTree` for `faceCentredElements`. -/
private def faceCentredLabels : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(72, 391251, 39, 22, 0), (69, 391251, 14, 22, 0), (54, 153230, 28, 2, 0), (39, 153230, 2, 0, 0),
    (54, 21275, 13, 20, 0), (39, 21275, 20, 0, 0), (54, 453775, 15, 22, 0), (39, 453775, 22, 0, 0),
    (54, 393295, 28, 19, 0), (39, 393295, 19, 0, 0), (65, 391251, 39, 18, 0),
    (62, 722400, 11, 10, 8), (48, 722400, 11, 8, 0), (53, 391251, 10, 18, 0),
    (49, 391251, 47, 18, 0), (35, 391251, 18, 0, 0), (62, 1653226, 11, 10, 7),
    (49, 531400, 28, 7, 0), (48, 1653226, 11, 7, 0), (53, 531400, 10, 7, 0), (35, 531400, 7, 0, 0),
    (62, 140775, 33, 10, 21), (48, 140775, 33, 21, 0), (49, 1580751, 30, 9, 0),
    (53, 1580751, 10, 9, 0), (35, 1580751, 9, 0, 0), (23, 391251, 17, 31, 0),
    (18, 140775, 33, 27, 0), (51, 140775, 41, 27, 0), (16, 140775, 27, 0, 0),
    (51, 722400, 41, 45, 0), (18, 722400, 11, 45, 0), (16, 722400, 45, 0, 0),
    (18, 1653226, 11, 4, 0), (51, 1653226, 43, 4, 0), (16, 1653226, 4, 0, 0),
    (21, 391251, 14, 17, 0), (36, 316150, 36, 44, 0), (17, 21275, 13, 44, 0),
    (11, 316150, 44, 0, 0), (17, 153230, 28, 5, 0), (36, 96905, 37, 17, 0), (11, 96905, 17, 0, 0),
    (36, 468900, 36, 29, 0), (17, 453775, 15, 29, 0), (11, 468900, 29, 0, 0),
    (17, 393295, 28, 35, 0), (36, 325245, 42, 35, 0), (11, 325245, 35, 0, 0),
    (44, 391251, 16, 39, 10), (30, 1565121, 28, 36, 0), (33, 1637605, 10, 28, 0),
    (14, 391251, 16, 14, 0), (10, 1637605, 28, 0, 0), (45, 1562630, 33, 10, 41),
    (31, 471400, 14, 38, 0), (44, 453775, 11, 40, 10), (33, 315651, 10, 11, 0),
    (30, 143225, 30, 38, 0), (30, 80775, 15, 38, 0), (31, 1562630, 33, 41, 0),
    (25, 78280, 38, 0, 0), (15, 1562630, 33, 11, 0), (44, 21275, 33, 37, 10),
    (33, 531400, 10, 33, 0), (30, 21275, 33, 37, 0), (14, 21275, 33, 13, 0), (10, 531400, 33, 0, 0),
    (30, 531400, 47, 1, 0), (33, 21275, 10, 13, 0), (25, 1563255, 1, 0, 0), (14, 453775, 11, 15, 0),
    (33, 81400, 10, 30, 0), (10, 81400, 30, 0, 0), (33, 453775, 10, 15, 0), (30, 453775, 11, 40, 0),
    (25, 469255, 42, 0, 0), (31, 469880, 11, 41, 0), (30, 77725, 13, 37, 0), (25, 543755, 43, 0, 0),
    (33, 703650, 10, 47, 0), (25, 96880, 37, 0, 0), (10, 315651, 11, 0, 0), (30, 391251, 16, 39, 0),
    (33, 331251, 10, 16, 0), (10, 331251, 16, 0, 0), (10, 21275, 13, 0, 0), (30, 331251, 14, 39, 0),
    (25, 469381, 39, 0, 0), (33, 391251, 10, 14, 0), (26, 391251, 10, 0, 0), (10, 391251, 14, 0, 0),
    (25, 75630, 40, 0, 0), (10, 453775, 15, 0, 0), (25, 63150, 41, 0, 0), (25, 468900, 36, 0, 0),
    (10, 703650, 47, 0, 0), (8, 391251, 0, 0, 0)]

/-- The multiplication table of the 24 matrices of `hexagonalElements`, in the order of that list.
It is packed as described in `mulIdx`. -/
private def hexagonalTable : List ℕ :=
  [8135923166407745605679949624286930577137728, 768722153520206424508478116492815116554497,
    414912246707971417560184534608156870066498, 4939049996822545731343346715701047866716547,
    1780898340179787346443336484632519964930692, 1427059654301623547100883247409351878550213,
    2466719011574700255393125042294582382220038, 2112909108595840663534997170484002704376647,
    3246578676639590118875731344873702881026248, 2892768776855210039592741174805742754476937,
    3909421723831548407060970078288787551896778, 3502017351257120519780900848469256563143947,
    4540831648586691358706741103890881103881548, 4187008664214227765112927481839160797517197,
    1100748659767755360653512451306629485060558, 5674651357807207646400505147999886519603727,
    5320841458021111782223065830995223358243408, 6360487767681715117826389334348369325813777,
    6006677867897335038543399377075491592472018, 7018670832949528687242570066259000723317843,
    6664860933164368705734830496742148616295572, 7791114506512650497632395935016591255208917,
    7319396766590165240758620513049938850804758, 116232104628463628065925549779745953550487]

/-- A tree of case distinctions with 54 leaves, for the check `verify` with the table
`hexagonalTable`. -/
private def hexagonalTree : Tree :=
  .node 5 [5, 19, 4] [] (.node 6 [6] [] (.node 1 [1] [] (.leaf 0) [4, 5, 6, 4] (.leaf 1)) [4, 5, 4]
    (.node 1 [1] [1] (.leaf 2) [4, 5, 4] (.node 3 [3] [] (.leaf 3) [4, 5, 4] (.leaf 4)))) [] (.node
    20 [20, 4, 4] [] .fail [] (.node 1 [1, 4, 1] [1, 4] (.node 7 [7] [7] (.leaf 5) [1, 4, 4] (.node
    3 [3] [] (.leaf 6) [1, 4, 4] (.leaf 7))) [] (.node 17 [17, 19, 4] [] .fail [] (.node 18
    [18, 19, 4] [2] (.node 3 [3] [3] (.leaf 8) [2, 4, 4] (.node 6 [6] [] (.leaf 9) [2, 4, 4] (.leaf
    10))) [] (.node 2 [2, 4, 2] [] .fail [] (.node 19 [19] [4] (.node 13 [13] [13] (.leaf 11) [4, 4]
    (.node 7 [7] [7] (.leaf 12) [4, 4] (.node 6 [6] [6] (.leaf 13) [4, 4] (.node 3 [3] [] (.leaf 14)
    [4, 4] (.leaf 15))))) [] (.node 4 [4] [] .fail [] (.node 12 [] [12] (.node 9 [9] [] (.node 8 [8]
    [] (.leaf 16) [9, 11] (.leaf 17)) [12] (.node 13 [12] [13] (.leaf 18) [12] (.node 8 [8] []
    (.leaf 19) [12] (.leaf 20)))) [] (.node 6 [] [6] (.node 11 [6] [] (.node 7 [7] [] (.leaf 21)
    [6, 11] (.leaf 22)) [6] (.node 10 [6] [10] (.leaf 23) [6] (.node 7 [6] [] (.leaf 24) [6] (.leaf
    25)))) [] (.node 9 [] [9] (.node 10 [9] [10] (.leaf 26) [9] (.node 8 [8] [] (.leaf 27) [9]
    (.leaf 28))) [] (.node 22 [] [22] (.node 10 [10] [] (.node 3 [3] [] (.leaf 29) [10, 14] (.leaf
    30)) [22] (.node 21 [21] [21] (.leaf 31) [22] (.node 3 [3] [] (.leaf 32) [22] (.leaf 33)))) []
    (.node 21 [] [21] (.node 3 [3] [3] (.leaf 34) [21] (.node 11 [11] [] (.leaf 35) [21] (.leaf
    36))) [] (.node 8 [] [8] (.node 11 [8] [] (.leaf 37) [8] (.leaf 38)) [] (.node 3 [] [3] (.node
    14 [3] [] (.leaf 39) [3] (.leaf 40)) [] (.node 16 [] [16] (.node 7 [7] [7] (.leaf 41) [16]
    (.node 15 [15] [] (.leaf 42) [16] (.leaf 43))) [] (.node 23 [] [23] (.node 10 [10] [] (.leaf 44)
    [23] (.leaf 45)) [] (.node 7 [] [7] (.node 11 [7] [] (.leaf 46) [7] (.leaf 47)) [] (.node 13 []
    [13] (.leaf 48) [] (.node 11 [] [11] (.leaf 49) [] (.node 14 [] [14] (.leaf 50) [] (.node 10 []
    [10] (.leaf 51) [] (.node 15 [] [] (.leaf 52) [] (.leaf 53)))))))))))))))))))))))

/-- The 24 integer matrices of determinant $1$ or $-1$ that map each vector of the second list of
`frames` to a vector of this list or the opposite of one, coded by `balancedMat 3`. `frames_ok`
checks that the list contains all of them. -/
private def hexagonalElements : List IntMat :=
  [6643, 6595, 13156, 6730, 6756, 13317, 6751, 13312, 6621, 13182, 6725, 13286,
  6591, 13152, 13291, 6698, 13259, 6699, 13260, 6620, 13181, 6647, 13208, 13204].map (balancedMat 3)

/-- The labels, in the sense of `conjOK`, of the leaves of `hexagonalTree` for `hexagonalElements`.
-/
private def hexagonalLabels : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(66, 391251, 16, 11, 20), (58, 391251, 20, 22, 0), (60, 391251, 11, 20, 0),
    (57, 391251, 16, 20, 0), (41, 391251, 20, 0, 0), (6, 391251, 16, 17, 0),
    (59, 391251, 15, 17, 0), (4, 391251, 17, 0, 0), (56, 391251, 15, 18, 0),
    (55, 391251, 16, 18, 0), (40, 391251, 18, 0, 0), (2, 391251, 16, 19, 0), (3, 391251, 19, 22, 0),
    (38, 391251, 19, 21, 0), (37, 391251, 15, 19, 0), (0, 391251, 19, 0, 0),
    (43, 391251, 11, 10, 9), (33, 63150, 11, 9, 0), (29, 18150, 13, 23, 0), (28, 391251, 10, 8, 0),
    (25, 391130, 12, 0, 0), (43, 391256, 11, 10, 16), (33, 18780, 11, 16, 0),
    (28, 391256, 10, 15, 0), (29, 75105, 7, 23, 0), (25, 1565021, 6, 0, 0), (13, 391251, 10, 9, 0),
    (29, 63150, 9, 23, 0), (10, 63150, 9, 0, 0), (43, 1563255, 11, 10, 14),
    (13, 1563255, 10, 14, 0), (29, 21275, 22, 23, 0), (33, 21275, 11, 22, 0), (10, 21275, 22, 0, 0),
    (28, 1563255, 10, 3, 0), (33, 66275, 11, 14, 0), (25, 391755, 21, 0, 0), (33, 18150, 11, 13, 0),
    (25, 391251, 8, 0, 0), (29, 66275, 14, 23, 0), (25, 1563255, 3, 0, 0), (13, 391256, 10, 16, 0),
    (29, 18780, 16, 23, 0), (10, 18780, 16, 0, 0), (32, 391251, 11, 10, 0), (24, 63150, 23, 0, 0),
    (33, 75105, 11, 7, 0), (10, 75105, 7, 0, 0), (10, 18150, 13, 0, 0), (26, 391251, 11, 0, 0),
    (10, 66275, 14, 0, 0), (9, 391251, 10, 0, 0), (25, 391256, 15, 0, 0), (8, 391251, 0, 0, 0)]

/-- The multiplication table of the 16 matrices of `tetragonalElements`, in the order of that list.
It is packed as described in `mulIdx`. -/
private def tetragonalTable : List ℕ :=
  [18843886473536289918948220992, 16329934451507755518621138945, 13793873048826942830235353346,
    12400859864054919941777809731, 10022945203178206870307868804, 8668608199900886376116949189,
    17624991665497875454584435270, 6267988253415470310563824263, 5049092937063388063093281480,
    15111039643505369713837363593, 3754036233692770123357413834, 2535141062608243302489190923,
    11356082851783545485311112076, 1431401538368595209284518861, 7585155006134809527497040654,
    135749308380812484534383439]

/-- A tree of case distinctions with 35 leaves, for the check `verify` with the table
`tetragonalTable`. -/
private def tetragonalTree : Tree :=
  .node 3 [3, 3] [] (.node 1 [1] [] (.node 2 [2] [] (.leaf 0) [1, 3, 8] (.leaf 1)) [3, 8] (.node 4
    [4] [4] (.leaf 2) [3, 8] (.node 2 [2] [] (.leaf 3) [3, 8] (.leaf 4)))) [] (.node 12 [12, 8] []
    .fail [] (.node 14 [14, 8] [5] (.node 4 [4] [4] (.leaf 5) [5, 8] (.node 2 [2] [] (.leaf 6)
    [5, 8] (.leaf 7))) [] (.node 5 [5, 5] [] .fail [] (.node 10 [] [10] (.node 1 [1] [] (.node 6 [6]
    [] (.leaf 8) [1, 7] (.leaf 9)) [10] (.node 6 [6] [6] (.leaf 10) [10] (.node 8 [8] [] (.leaf 11)
    [10] (.leaf 12)))) [] (.node 6 [] [6] (.node 1 [1] [1] (.leaf 13) [6] (.node 7 [6] [] (.leaf 14)
    [6] (.leaf 15))) [] (.node 4 [] [4] (.node 1 [1] [] (.node 8 [8] [] (.leaf 16) [1, 2] (.leaf
    17)) [4] (.node 11 [4] [11] (.leaf 18) [4] (.node 8 [4] [] (.leaf 19) [4] (.leaf 20)))) []
    (.node 13 [] [13] (.node 2 [2] [2] (.leaf 21) [13] (.node 1 [1] [] (.leaf 22) [13] (.leaf 23)))
    [] (.node 8 [] [8] (.node 1 [1] [] (.leaf 24) [8] (.leaf 25)) [] (.node 7 [] [7] (.node 9 [7] []
    (.leaf 26) [7] (.leaf 27)) [] (.node 15 [] [15] (.node 2 [2] [] (.leaf 28) [15] (.leaf 29)) []
    (.node 2 [] [2] (.leaf 30) [] (.node 11 [] [11] (.leaf 31) [] (.node 1 [] [1] (.leaf 32) []
    (.node 9 [] [] (.leaf 33) [] (.leaf 34)))))))))))))))

/-- The 16 integer matrices of determinant $1$ or $-1$ that map each vector of the fourth list of
`frames` to a vector of this list or the opposite of one, coded by `balancedMat 3`. `frames_ok`
checks that the list contains all of them. -/
private def tetragonalElements : List IntMat :=
  [6643, 11104, 13291, 831, 15391, 5283, 1638, 5280, 15395, 3747, 819, 13286,
  3735, 11099, 1635, 6647].map (balancedMat 3)

/-- The labels, in the sense of `conjOK`, of the leaves of `tetragonalTree` for
`tetragonalElements`. -/
private def tetragonalLabels : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(62, 391251, 13, 11, 14), (53, 457284, 11, 14, 0), (51, 391251, 15, 12, 0),
    (18, 391251, 13, 12, 0), (16, 391251, 12, 0, 0), (49, 457284, 7, 14, 0),
    (48, 391251, 13, 14, 0), (35, 457284, 14, 0, 0), (44, 78275, 7, 1, 11), (30, 78275, 7, 1, 0),
    (33, 78275, 11, 6, 0), (30, 327725, 8, 9, 0), (25, 75005, 10, 0, 0), (30, 141225, 6, 1, 0),
    (14, 78275, 7, 6, 0), (10, 78275, 6, 0, 0), (45, 316150, 13, 11, 15), (31, 1575130, 2, 4, 0),
    (33, 394376, 11, 13, 0), (31, 1889621, 8, 4, 0), (25, 18275, 4, 0, 0), (15, 316150, 13, 8, 0),
    (31, 316150, 13, 15, 0), (10, 394376, 13, 0, 0), (33, 411900, 11, 8, 0), (10, 411900, 8, 0, 0),
    (33, 375525, 11, 7, 0), (10, 375525, 7, 0, 0), (33, 66275, 11, 2, 0), (25, 391755, 15, 0, 0),
    (10, 66275, 2, 0, 0), (26, 391251, 11, 0, 0), (25, 1641380, 1, 0, 0), (25, 409380, 9, 0, 0),
    (8, 391251, 0, 0, 0)]

/-! ### Matrices that preserve a frame -/

/-- The `j`-th label of the list `l` passes `conjOK` for the list `E` and the set `Y`. -/
private def labelOK (E : List IntMat) (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (Y j : ℕ) : Bool :=
  conjOK E Y (l[j]?.getD (73, 0, 0, 0, 0))

/-- The check of a list `E` of matrices for a list `r` of integer vectors: `r` contains the standard
basis, and `E` contains every matrix of determinant $1$ or $-1$ whose columns are vectors of `r` or
their opposites and which maps the vectors of `r` to vectors of `r` or their opposites. -/
private def frameOK (r : List IntVec) (E : List IntMat) : Bool :=
  let u := signedVecs r
  [(1, 0, 0), (0, 1, 0), (0, 0, 1)].all r.contains &&
    u.all fun x ↦ u.all fun y ↦ u.all fun z ↦
      !((detVec x y z).natAbs == 1 && r.all fun v ↦ u.contains (mulVec (x, y, z) v)) ||
        E.contains (x, y, z)

/-- If `E` passes `frameOK` for `r`, it contains every integer matrix of determinant $1$ or $-1$
that maps the vectors of `r` to vectors of `r` or their opposites. -/
private theorem mem_of_frameOK {r : List IntVec} {E : List IntMat} (h : frameOK r E = true)
    {a : IntMat} (hdet : detMat a = 1 ∨ detMat a = -1)
    (ha : ∀ v ∈ r, mulVec a v ∈ signedVecs r) : a ∈ E := by
  simp only [frameOK, Bool.and_eq_true] at h
  have hb (v : IntVec) (hv : v ∈ [((1, 0, 0) : IntVec), (0, 1, 0), (0, 0, 1)]) :
      mulVec a v ∈ signedVecs r :=
    ha v (List.contains_iff_mem.mp (List.all_eq_true.mp h.1 v hv))
  have h1 : a.1 ∈ signedVecs r := by simpa [mulVec] using hb (1, 0, 0) (by simp)
  have h2 : a.2.1 ∈ signedVecs r := by simpa [mulVec] using hb (0, 1, 0) (by simp)
  have h3 : a.2.2 ∈ signedVecs r := by simpa [mulVec] using hb (0, 0, 1) (by simp)
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.2 _ h1) _ h2) _ h3
  rw [Bool.or_eq_true, List.contains_iff_mem] at h
  refine h.resolve_left fun hn ↦ ?_
  rw [Bool.not_eq_true', Bool.and_eq_false_iff] at hn
  rcases hn with hn | hn
  · rw [beq_eq_false_iff_ne] at hn
    change detVec a.1 a.2.1 a.2.2 = 1 ∨ detVec a.1 a.2.1 a.2.2 = -1 at hdet
    omega
  · rw [List.all_eq_false] at hn
    obtain ⟨v, hv, hn⟩ := hn
    exact hn (List.contains_iff_mem.mpr (ha v hv))

/-- Let $P$ be a set of integer matrices that contains the identity matrix, is closed under products
and is contained in some list `E`. Then every $a \in P$ of determinant $1$ or $-1$ has a right
inverse in $P$. -/
private theorem exists_mulMat_eq_oneMat_of_subset {E : List IntMat} {P : IntMat → Prop}
    (hone : P oneMat) (hmul : ∀ a b, P a → P b → P (mulMat a b)) (hE : ∀ a, P a → a ∈ E)
    {a : IntMat} (ha : P a) (hdet : detMat a = 1 ∨ detMat a = -1) :
    ∃ b, P b ∧ mulMat a b = oneMat := by
  classical
  have hmem (b : IntMat) : b ∈ E.dedup.filter (P ·) ↔ P b := by
    simpa using hE b
  have hadj (b : IntMat) : mulMat (adjMat a) (mulMat a b) = detMat a • b := by
    ext <;> simp [mulMat, mulVec, adjMat, detMat, detVec] <;> ring
  obtain ⟨b, hb, h⟩ := exists_mem_of_length_le (R := fun b c ↦ mulMat a b = c)
    (E.nodup_dedup.filter _) le_rfl
    (fun b hb ↦ ⟨_, (hmem _).mpr (hmul a b ha ((hmem b).mp hb)), rfl⟩)
    (fun b _ c _ d h h' ↦ by
      have h1 := (hadj b).symm.trans ((congrArg _ (h.trans h'.symm)).trans (hadj c))
      rcases hdet with e | e <;> simpa [e] using h1) oneMat ((hmem _).mpr hone)
  exact ⟨b, (hmem b).mp hb, h⟩

/-- The statement of `exists_conj_pointGroup` for one list `r`, from the checks of a multiplication
table, of the matrices that preserve `r` up to signs, and of a tree whose labels pass `conjOK`. -/
private theorem exists_conj_of_verify {T gs : List ℕ} {E : List IntMat} {r : List IntVec}
    {ok : ℕ → ℕ → Bool} {t : Tree} (hT : tableOK T gs = true) (hE : elementsOK T gs E = true)
    (hr : frameOK r E = true) (hv : verify T ok t (2 ^ 0) 0 = true)
    (hok : ∀ Y j, ok Y j = true → ∃ e, conjOK E Y e = true) {P : IntMat → Prop}
    (hone : P oneMat) (hmul : ∀ a b, P a → P b → P (mulMat a b))
    (hP : ∀ a, P a → (detMat a = 1 ∨ detMat a = -1) ∧ ∀ v ∈ r, mulVec a v ∈ signedVecs r) :
    ∃ k < 73, ∃ m, detMat m = 1 ∧ (∀ a, P a → ∃ b ∈ pointGroup k, mulMat m a = mulMat b m) ∧
      ∀ b ∈ pointGroup k, ∃ a, P a ∧ mulMat m a = mulMat b m := by
  have hE' := hE
  simp only [elementsOK, Bool.and_eq_true, beq_iff_eq] at hE'
  obtain ⟨⟨⟨⟨hlen, h1⟩, -⟩, -⟩, -⟩ := hE'
  have hinv {a : IntMat} (ha : P a) : ∃ b, P b ∧ mulMat a b = oneMat :=
    exists_mulMat_eq_oneMat_of_subset hone hmul
      (fun a ha ↦ mem_of_frameOK hr (hP a ha).1 (hP a ha).2) ha (hP a ha).1
  have hright (a b : IntMat) (hb : P b) (hab : P (mulMat a b)) : P a := by
    obtain ⟨c, hc, h⟩ := hinv hb
    have h1 := hmul _ c hab hc
    rwa [mulMat_assoc, h, mulMat_oneMat] at h1
  have hleft (a b : IntMat) (ha : P a) (hab : P (mulMat a b)) : P b := by
    obtain ⟨c, hc, h⟩ := hinv ha
    obtain ⟨d, -, h'⟩ := hinv hc
    have hd : d = a := by rw [← mulMat_oneMat a, ← h', ← mulMat_assoc, h, oneMat_mulMat]
    have h1 := hmul c _ hc hab
    rwa [← mulMat_assoc, ← hd, h', oneMat_mulMat] at h1
  let Q (i : ℕ) : Prop := ∃ a, E[i]? = some a ∧ P a
  have get (i : ℕ) (hi : i < T.length) : ∃ a, E[i]? = some a :=
    ⟨_, List.getElem?_eq_getElem (hlen ▸ hi)⟩
  have hQ : IsTableClosed T Q := by
    refine ⟨?_, ?_, ?_⟩
    · rintro i - j - ⟨a, ha, hPa⟩ ⟨b, hb, hPb⟩
      exact ⟨_, getElem?_mulIdx hT hE i ha hb, hmul a b hPa hPb⟩
    · rintro i - j hj ⟨a, ha, hPa⟩ ⟨c, hc, hPc⟩
      obtain ⟨b, hb⟩ := get j hj
      rw [getElem?_mulIdx hT hE i ha hb, Option.some_inj] at hc
      exact ⟨b, hb, hleft a b hPa (hc ▸ hPc)⟩
    · rintro i hi j - ⟨b, hb, hPb⟩ ⟨c, hc, hPc⟩
      obtain ⟨a, ha⟩ := get i hi
      rw [getElem?_mulIdx hT hE i ha hb, Option.some_inj] at hc
      exact ⟨a, ha, hright a b hPb (hc ▸ hPc)⟩
  have hlt (i : ℕ) (h : Q i) : i < T.length := by
    obtain ⟨a, ha, -⟩ := h
    exact hlen ▸ (List.getElem?_eq_some_iff.mp ha).1
  obtain ⟨Y, j, hj, hY⟩ := exists_of_verify hQ hlt t (Y := 2 ^ 0) (N := 0) (by
    intro i hi
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
    exact hi ▸ ⟨oneMat, h1, hone⟩) (by simp) hv
  obtain ⟨e, he⟩ := hok Y j hj
  refine exists_conj_of_conjOK he hone hmul fun a ↦ ⟨fun ha ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (mem_of_frameOK hr (hP a ha).1 (hP a ha).2)
    exact ⟨i, (hY i).mp ⟨a, hi, ha⟩, hi⟩
  · rintro ⟨i, hi, hE⟩
    obtain ⟨b, hb, hPb⟩ := (hY i).mpr hi
    rw [hE, Option.some_inj] at hb
    exact hb ▸ hPb

/-! ### Checks of the tables -/

/-- The three multiplication tables pass `tableOK`, with the generators at places `1`, `2` and,
except for `cubicTable`, `3`. -/
private theorem tables_ok : tableOK cubicTable [1, 2] = true ∧
    tableOK hexagonalTable [1, 2, 3] = true ∧ tableOK tetragonalTable [1, 2, 3] = true := by
  decide +kernel

/-- `primitiveElements` has the multiplication table `cubicTable`. -/
private theorem primitiveElements_ok : elementsOK cubicTable [1, 2] primitiveElements = true := by
  decide +kernel

/-- `bodyCentredElements` has the multiplication table `cubicTable`. -/
private theorem bodyCentredElements_ok :
    elementsOK cubicTable [1, 2] bodyCentredElements = true := by
  decide +kernel

/-- `faceCentredElements` has the multiplication table `cubicTable`. -/
private theorem faceCentredElements_ok :
    elementsOK cubicTable [1, 2] faceCentredElements = true := by
  decide +kernel

/-- `hexagonalElements` has the multiplication table `hexagonalTable`. -/
private theorem hexagonalElements_ok :
    elementsOK hexagonalTable [1, 2, 3] hexagonalElements = true := by
  decide +kernel

/-- `tetragonalElements` has the multiplication table `tetragonalTable`. -/
private theorem tetragonalElements_ok :
    elementsOK tetragonalTable [1, 2, 3] tetragonalElements = true := by
  decide +kernel

/-- `cubicTree` passes `verify`, starting from the set $\{0\}$ of members and the empty set of
non-members, with the labels of all three lists of 48 matrices. -/
private theorem cubic_ok : verify cubicTable (fun Y j ↦
    labelOK primitiveElements primitiveLabels Y j &&
      labelOK bodyCentredElements bodyCentredLabels Y j &&
        labelOK faceCentredElements faceCentredLabels Y j) cubicTree (2 ^ 0) 0 = true := by
  decide +kernel

/-- `hexagonalTree` passes `verify`, starting from the set $\{0\}$ of members and the empty set of
non-members. -/
private theorem hexagonal_ok : verify hexagonalTable (labelOK hexagonalElements hexagonalLabels)
    hexagonalTree (2 ^ 0) 0 = true := by
  decide +kernel

/-- `tetragonalTree` passes `verify`, starting from the set $\{0\}$ of members and the empty set of
non-members. -/
private theorem tetragonal_ok : verify tetragonalTable
    (labelOK tetragonalElements tetragonalLabels) tetragonalTree (2 ^ 0) 0 = true := by
  decide +kernel

/-- The five lists of matrices pass `frameOK` for the five lists of `frames`. -/
private theorem frames_ok : ([primitiveElements, hexagonalElements, bodyCentredElements,
    tetragonalElements, faceCentredElements].zip frames).all (fun p ↦ frameOK p.2 p.1) = true := by
  decide +kernel

/-- **Groups of matrices that preserve a frame.** Let $r$ be one of the five lists of `frames`, and
let $P$ be a set of integer matrices that contains the identity matrix and is closed under products.
Suppose that every $a \in P$ has determinant $1$ or $-1$ and maps each vector of $r$ to a vector of
$r$ or the opposite of one. Then there are an entry `k < 73` of `pointGroupTable` and an integer
matrix $m$ of determinant $1$ such that $m P m^{-1}$ is the set of the matrices of the entry: each
$a \in P$ satisfies $m a = b m$ for some $b$ in the entry, and each $b$ in the entry satisfies $m a
= b m$ for some $a \in P$. -/
theorem exists_conj_pointGroup {r : List IntVec} (hr : r ∈ frames) {P : IntMat → Prop}
    (hone : P oneMat) (hmul : ∀ a b, P a → P b → P (mulMat a b))
    (hP : ∀ a, P a → (detMat a = 1 ∨ detMat a = -1) ∧ ∀ v ∈ r, mulVec a v ∈ signedVecs r) :
    ∃ k < 73, ∃ m, detMat m = 1 ∧ (∀ a, P a → ∃ b ∈ pointGroup k, mulMat m a = mulMat b m) ∧
      ∀ b ∈ pointGroup k, ∃ a, P a ∧ mulMat m a = mulMat b m := by
  have hF {E : List IntMat} {r : List IntVec} (h : (E, r) ∈ [primitiveElements,
      hexagonalElements, bodyCentredElements, tetragonalElements, faceCentredElements].zip frames) :
      frameOK r E = true := List.all_eq_true.mp frames_ok _ h
  obtain ⟨hT, hT₁, hT₂⟩ := tables_ok
  simp only [frames, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · refine exists_conj_of_verify hT primitiveElements_ok (hF (by simp [frames])) cubic_ok ?_
      hone hmul hP
    simp only [Bool.and_eq_true]
    exact fun Y j h ↦ ⟨_, h.1.1⟩
  · exact exists_conj_of_verify hT₁ hexagonalElements_ok (hF (by simp [frames]))
      hexagonal_ok (fun Y j h ↦ ⟨_, h⟩) hone hmul hP
  · refine exists_conj_of_verify hT bodyCentredElements_ok (hF (by simp [frames])) cubic_ok ?_
      hone hmul hP
    simp only [Bool.and_eq_true]
    exact fun Y j h ↦ ⟨_, h.1.2⟩
  · exact exists_conj_of_verify hT₂ tetragonalElements_ok (hF (by simp [frames]))
      tetragonal_ok (fun Y j h ↦ ⟨_, h⟩) hone hmul hP
  · refine exists_conj_of_verify hT faceCentredElements_ok (hF (by simp [frames])) cubic_ok ?_
      hone hmul hP
    simp only [Bool.and_eq_true]
    exact fun Y j h ↦ ⟨_, h.2⟩

end MathlibExt.Geometry.SpaceGroups
