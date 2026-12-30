/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.Lemmas
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! # Two torus covers with identical loopwise monodromy data

Both domains are three copies of the two-torus. On the left use simultaneous doubling and two
identity maps; on the right use the three connected double covers coming from the nonzero
winding parities. Every individual loop gives conjugate sheet permutations; the conjugating
bijection cannot be chosen independently of the loop. We also determine the single relation
on the orbit multiplicities of finite Klein-four actions invisible to all individual fixed counts.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.3, pp. 68–70, for the permutation description of covering spaces. The
  six-sheet pair and the sharp bound for Klein-four actions are derived here.
-/

public section

noncomputable section

open Set Function Equiv Topology

namespace LoopwiseCover

abbrev Parity := ZMod 2 × ZMod 2

abbrev ThreeTori := Fin 3 × (UnitAddCircle × UnitAddCircle)

private lemma twice (k : ZMod 2) : 2 • ZMod.toAddCircle k = 0 := by
  rw [← map_nsmul, show 2 • k = 0 by decide +revert, map_zero]

private lemma ker {a b : UnitAddCircle} (h : 2 • a = 2 • b) :
    ∃ k : ZMod 2, ZMod.toAddCircle k + b = a := by
  have hz : 2 • (a - b) = 0 := by rw [nsmul_sub, h, sub_self]
  obtain ⟨j, _, hj⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)).mp hz
  refine ⟨j, ?_⟩; have he : ZMod.toAddCircle (j : ZMod 2) = a - b := by
    rw [ZMod.toAddCircle_natCast]; simpa only [mul_one] using hj
  rw [he, sub_add_cancel]

private abbrev dbl (x : UnitAddCircle) := 2 • x

private lemma dCov : IsCoveringMap dbl :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap

abbrev doubleBoth := Prod.map (fun a : UnitAddCircle ↦ 2 • a) (fun b : UnitAddCircle ↦ 2 • b)

private lemma sCov : IsCoveringMap doubleBoth := dCov.prodMap dCov

private lemma ontoS : Surjective doubleBoth := by
  have h := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).surjective
  exact h.prodMap h

private def shear : UnitAddCircle × UnitAddCircle ≃ₜ (UnitAddCircle × UnitAddCircle) where
  toFun z := (z.1, z.2 - z.1)
  invFun z := (z.1, z.2 + z.1)
  left_inv z := Prod.ext rfl (sub_add_cancel ..)
  right_inv z := Prod.ext rfl (add_sub_cancel_right ..)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def leftMap (i : Fin 3) :
    (UnitAddCircle × UnitAddCircle) → (UnitAddCircle × UnitAddCircle) :=
  if i = 0 then doubleBoth else id

private def rightMap (i : Fin 3) :
    (UnitAddCircle × UnitAddCircle) → (UnitAddCircle × UnitAddCircle) :=
  if i = 0 then Prod.map dbl id
  else if i = 1 then Prod.map id dbl
  else shear ∘ Prod.map id dbl

private lemma lc (i : Fin 3) : IsCoveringMap (leftMap i) := by
  unfold leftMap; split_ifs
  · exact sCov
  · exact (Homeomorph.refl _).isCoveringMap

private lemma rc (i : Fin 3) : IsCoveringMap (rightMap i) := by
  unfold rightMap
  split_ifs
  · exact dCov.prodMap (Homeomorph.refl _).isCoveringMap
  · exact (Homeomorph.refl _).isCoveringMap.prodMap dCov
  · exact ((Homeomorph.refl _).isCoveringMap.prodMap dCov).homeomorph_comp _

def left (z : ThreeTori) := leftMap z.1 z.2

def right (z : ThreeTori) := rightMap z.1 z.2

private lemma of_pieces
    (f : Fin 3 → (UnitAddCircle × UnitAddCircle) → (UnitAddCircle × UnitAddCircle))
    (h : ∀ i, IsCoveringMap (f i)) :
    IsCoveringMap (fun z : ThreeTori ↦ f z.1 z.2) := by
  apply isLocalHomeomorph_iff_isCoveringMap.mp; rintro ⟨i, z⟩
  let inc (b : UnitAddCircle × UnitAddCircle) : ThreeTori := (i, b)
  have emb : IsOpenEmbedding inc := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_const.prodMk continuous_id)
      (fun _ _ e ↦ congrArg Prod.snd e)
    intro U hu
    have eq : inc '' U = {i} ×ˢ U := by
      ext ⟨j, v⟩; simp [inc, Prod.ext_iff, and_comm, eq_comm]
    change IsOpen (inc '' U); rw [eq]; exact (isOpen_discrete _).prod hu
  have H : IsLocalHomeomorphOn ((fun z : ThreeTori ↦ f z.1 z.2) ∘ inc) univ :=
    (h i).isLocalHomeomorph.isLocalHomeomorphOn
  exact H.of_comp_right emb.isLocalHomeomorph.isLocalHomeomorphOn _
    (mem_image_of_mem _ (mem_univ z))

theorem left_cov : IsCoveringMap left := of_pieces _ lc

theorem right_cov : IsCoveringMap right := of_pieces _ rc

abbrev LeftSheet := Parity ⊕ Bool

abbrev RightSheet := Fin 3 × (ZMod 2)

private def shift (w : Parity) (z : UnitAddCircle × UnitAddCircle) :
    (UnitAddCircle × UnitAddCircle) :=
  (ZMod.toAddCircle w.1 + z.1, ZMod.toAddCircle w.2 + z.2)

private lemma square_shift (w : Parity) (z : UnitAddCircle × UnitAddCircle) :
    doubleBoth (shift w z) = doubleBoth z := by
  ext <;> simp [shift, doubleBoth, twice]

private def lpt (z : UnitAddCircle × UnitAddCircle) : LeftSheet → ThreeTori
  | .inl w => (0, shift w z)
  | .inr b => (if b then 2 else 1, doubleBoth z)

private def rpt (z : UnitAddCircle × UnitAddCircle) (w : RightSheet) : ThreeTori :=
  (w.1,
    if w.1 = 0 then (ZMod.toAddCircle w.2 + z.1, dbl z.2)
    else if w.1 = 1 then (dbl z.1, ZMod.toAddCircle w.2 + z.2)
    else (dbl z.1, ZMod.toAddCircle w.2 + (z.2 + z.1)))

private lemma pl (z : UnitAddCircle × UnitAddCircle) (i : LeftSheet) :
    left (lpt z i) = doubleBoth z := by
  rcases i with v | b
  · exact square_shift v z
  · cases b <;> rfl

private lemma pr (z : UnitAddCircle × UnitAddCircle) (w : RightSheet) :
    right (rpt z w) = doubleBoth z := by
  rcases w with ⟨i, k⟩
  fin_cases i <;> apply Prod.ext <;>
    simp [right, rightMap, rpt, shear, dbl, doubleBoth, twice]

private lemma lcont (i : LeftSheet) : Continuous (fun z ↦ lpt z i) := by
  rcases i with w | b
  · change Continuous fun z : UnitAddCircle × UnitAddCircle ↦
      ((0 : Fin 3), ZMod.toAddCircle w.1 + z.1, ZMod.toAddCircle w.2 + z.2)
    fun_prop
  · exact continuous_const.prodMk sCov.continuous

private lemma rcont (w : RightSheet) : Continuous (fun z ↦ rpt z w) := by
  rcases w with ⟨i, k⟩; fin_cases i
  · change Continuous fun z : UnitAddCircle × UnitAddCircle ↦
      ((0 : Fin 3), ZMod.toAddCircle k + z.1, 2 • z.2)
    fun_prop
  · change Continuous fun z : UnitAddCircle × UnitAddCircle ↦
      ((1 : Fin 3), 2 • z.1, ZMod.toAddCircle k + z.2)
    fun_prop
  · change Continuous fun z : UnitAddCircle × UnitAddCircle ↦
      ((2 : Fin 3), 2 • z.1, ZMod.toAddCircle k + (z.2 + z.1))
    fun_prop

private lemma shift_inj (z : UnitAddCircle × UnitAddCircle) : Injective (fun w ↦ shift w z) := by
  intro a b h
  exact Prod.ext
    (ZMod.toAddCircle_injective 2 (add_right_cancel (congrArg Prod.fst h)))
    (ZMod.toAddCircle_injective 2 (add_right_cancel (congrArg Prod.snd h)))

private lemma shift_exists {z w : UnitAddCircle × UnitAddCircle}
    (h : doubleBoth w = doubleBoth z) :
    ∃ v, shift v z = w := by
  obtain ⟨a, ha⟩ := ker (congrArg Prod.fst h)
  obtain ⟨b, hb⟩ := ker (congrArg Prod.snd h)
  exact ⟨(a, b), Prod.ext ha hb⟩

def leftLabels (z : UnitAddCircle × UnitAddCircle) : LeftSheet ≃ left ⁻¹' {doubleBoth z} := by
  let f (i : LeftSheet) : left ⁻¹' {doubleBoth z} := ⟨lpt z i, pl z i⟩
  apply Equiv.ofBijective f; constructor
  · intro i j h; have eq := congrArg Subtype.val h; have slot := congrArg Prod.fst eq
    rcases i with u | b <;> rcases j with v | c
    · exact congrArg Sum.inl (shift_inj z (congrArg Prod.snd eq))
    · cases c <;> norm_num [f, lpt] at slot
    · cases b <;> norm_num [f, lpt] at slot
    · cases b <;> cases c <;> first | rfl | norm_num [f, lpt] at slot
  · rintro ⟨⟨i, w⟩, hw⟩; fin_cases i
    · obtain ⟨v, he⟩ := shift_exists (show doubleBoth w = doubleBoth z from hw)
      exact ⟨.inl v, Subtype.ext (Prod.ext rfl he)⟩
    · exact ⟨.inr false, Subtype.ext (Prod.ext rfl (show w = doubleBoth z from hw).symm)⟩
    · exact ⟨.inr true, Subtype.ext (Prod.ext rfl (show w = doubleBoth z from hw).symm)⟩

def rightLabels (z : UnitAddCircle × UnitAddCircle) : RightSheet ≃ right ⁻¹' {doubleBoth z} := by
  let f (i : RightSheet) : right ⁻¹' {doubleBoth z} := ⟨rpt z i, pr z i⟩
  apply Equiv.ofBijective f; constructor
  · rintro ⟨i, k⟩ ⟨j, l⟩ h
    have eq := congrArg Subtype.val h
    obtain rfl : i = j := congrArg Prod.fst eq
    apply congrArg (Prod.mk i); apply ZMod.toAddCircle_injective 2
    fin_cases i
    · exact add_right_cancel (congrArg (fun v : ThreeTori ↦ v.2.1) eq)
    · exact add_right_cancel (congrArg (fun v : ThreeTori ↦ v.2.2) eq)
    · exact add_right_cancel (congrArg (fun v : ThreeTori ↦ v.2.2) eq)
  · rintro ⟨⟨i, w⟩, hw⟩; have h : rightMap i w = doubleBoth z := hw
    fin_cases i
    · obtain ⟨k, hk⟩ := ker (congrArg Prod.fst h)
      exact ⟨(0, k), Subtype.ext (Prod.ext rfl (Prod.ext hk (congrArg Prod.snd h).symm))⟩
    · obtain ⟨k, hk⟩ := ker (congrArg Prod.snd h)
      exact ⟨(1, k), Subtype.ext (Prod.ext rfl (Prod.ext (congrArg Prod.fst h).symm hk))⟩
    · have hx : w.1 = dbl z.1 := congrArg Prod.fst h
      have hy : dbl w.2 - w.1 = dbl z.2 := congrArg Prod.snd h
      have hz : 2 • w.2 = 2 • (z.2 + z.1) := by
        rw [nsmul_add]; change dbl w.2 = dbl z.2 + dbl z.1
        rw [← hx]; exact eq_add_of_sub_eq hy
      obtain ⟨k, hk⟩ := ker hz; exact ⟨(2, k), Subtype.ext (Prod.ext rfl (Prod.ext hx.symm hk))⟩

private def chi (i : Fin 3) (v : Parity) : ZMod 2 :=
  if i = 0 then v.1 else if i = 1 then v.2 else v.1 + v.2

def lperm (v : Parity) : Perm LeftSheet := Equiv.sumCongr (Equiv.addLeft v) (Equiv.refl _)

def rperm (v : Parity) : Perm RightSheet := Equiv.prodCongrRight fun i ↦ Equiv.addLeft (chi i v)

-- Match the two singleton labels with the fixed pair selected by a nonzero parity.
private def corr (v : Parity) : LeftSheet → RightSheet
  | .inr b => (if v.1 = 0 then 0 else if v.2 = 0 then 1 else 2, if b then 1 else 0)
  | .inl (a, b) =>
    if v.1 = 0 then (if a = 0 then 1 else 2, b)
    else if v.2 = 0 then (if b = 0 then 0 else 2, a)
    else (if a + b = 0 then 0 else 1, a)

private lemma good (v : Parity) :
    Bijective (corr v) ∧ ∀ i, corr v (lperm v i) = rperm v (corr v i) := by
  revert v; decide

private lemma lshift (z : UnitAddCircle × UnitAddCircle) (v : Parity) (i : LeftSheet) :
    lpt (shift v z) i = lpt z (lperm v i) := by
  rcases i with w | b
  · apply congrArg (Prod.mk (0 : Fin 3))
    apply Prod.ext <;> simp [shift, map_add, add_comm, add_left_comm]
  · exact congrArg (Prod.mk _) (square_shift v z)

private lemma rshift (z : UnitAddCircle × UnitAddCircle) (v : Parity) (i : RightSheet) :
    rpt (shift v z) i = rpt z (rperm v i) := by
  rcases i with ⟨j, k⟩
  fin_cases j <;>
    simp [rpt, rperm, chi, shift, dbl, twice, map_add, add_comm, add_left_comm, add_assoc]

private def turn {x : UnitAddCircle} (c : Path x x) : ZMod 2 :=
  (AddCircle.windingNumber (.of (.mk c)) : ℤ)

def wind {x : UnitAddCircle × UnitAddCircle} (c : Path x x) : Parity :=
  (turn (c.map continuous_fst), turn (c.map continuous_snd))

private lemma half_end {x z : UnitAddCircle} (hz : dbl z = x) (c : Path x x) :
    ∃ l : C(unitInterval, UnitAddCircle), dbl ∘ l = c ∧ l 0 = z ∧
      l 1 = ZMod.toAddCircle (turn c) + z := by
  obtain ⟨b, hb⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective z
  let h := AddCircle.isCoveringMap_coe (1 : ℝ)
  have start : c 0 = (↑(2 * b) : UnitAddCircle) := by
    rw [c.source, ← hz, ← hb]
    change 2 • (↑b : UnitAddCircle) = _
    rw [← AddCircle.coe_nsmul]
    congr 1
    norm_num [nsmul_eq_mul]
  let f := h.liftPath c (2 * b) start
  have from0 : f 0 = 2 * b := h.liftPath_zero ..
  have to1 : (AddCircle.windingNumber (.of (.mk c)) : ℝ) = f 1 - f 0 := by
    simpa using AddCircle.windingNumber_eq_div c f (h.liftPath_lifts ..)
  refine ⟨⟨fun t ↦ ↑(f t / 2 : ℝ), by fun_prop⟩, ?_, ?_, ?_⟩
  · funext t; change 2 • ((↑(f t / 2 : ℝ)) : UnitAddCircle) = c t
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    convert congrFun (h.liftPath_lifts c (2 * b) start) t using 1
    congr 1
    ring
  · change (↑(f 0 / 2) : UnitAddCircle) = z
    rw [from0, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hb
  · change (↑(f 1 / 2) : UnitAddCircle) = ZMod.toAddCircle _ + z
    unfold turn
    rw [← hb, ZMod.toAddCircle_intCast, ← AddCircle.coe_add]
    congr 1
    push_cast
    linarith

/-- **Winding parity acts differently on two six-sheet torus fibers.**

Over the two-torus, take on the left simultaneous doubling in both coordinates together with
two identity components. On the right take the three double covers for the first, second, and
sum-of-coordinates parities. Choose a half of each base coordinate to label both fibers. If a
loop has winding parities $(u,v)$, its lift translates the four labels on the left by $(u,v)$
and fixes the two singleton labels. On the three pairs on the right it adds $u$, $v$, and
$u+v$ modulo two, respectively. These are forward endpoints of actual lifted paths.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The concrete six-sheet example and its parity computation are derived here. -/
theorem transport (z : UnitAddCircle × UnitAddCircle) (c : Path (doubleBoth z) (doubleBoth z)) :
    (∀ i, left_cov.monodromy (.mk c) (leftLabels z i) = leftLabels z (lperm (wind c) i)) ∧
    (∀ i, right_cov.monodromy (.mk c) (rightLabels z i) = rightLabels z (rperm (wind c) i)) := by
  obtain ⟨f, hf, f₀, f₁⟩ := half_end (z := z.1) rfl (c.map continuous_fst)
  obtain ⟨g, hg, g₀, g₁⟩ := half_end (z := z.2) rfl (c.map continuous_snd)
  let l : C(unitInterval, (UnitAddCircle × UnitAddCircle)) :=
    ⟨fun t ↦ (f t, g t), f.continuous.prodMk g.continuous⟩
  have hl (t) : doubleBoth (l t) = c t := Prod.ext (congrFun hf t) (congrFun hg t)
  have h₀ : l 0 = z := Prod.ext f₀ g₀
  have h₁ : l 1 = shift (wind c) z := Prod.ext f₁ g₁
  constructor
  · intro i
    let v : C(unitInterval, ThreeTori) := ⟨fun t ↦ lpt (l t) i, (lcont i).comp l.continuous⟩
    apply Subtype.ext
    refine (left_cov.monodromy_eq_apply_one (e := leftLabels z i) (γ := c) (Γ := v)
      (funext fun t ↦ (pl (l t) i).trans (hl t)) (congrArg (lpt · i) h₀)).trans ?_
    exact (congrArg (lpt · i) h₁).trans (lshift z _ i)
  · intro i
    let v : C(unitInterval, ThreeTori) := ⟨fun t ↦ rpt (l t) i, (rcont i).comp l.continuous⟩
    apply Subtype.ext
    refine (right_cov.monodromy_eq_apply_one (e := rightLabels z i) (γ := c) (Γ := v)
      (funext fun t ↦ (pr (l t) i).trans (hl t)) (congrArg (rpt · i) h₀)).trans ?_
    exact (congrArg (rpt · i) h₁).trans (rshift z _ i)

/-- **Two torus covers with conjugate sheet permutations for each individual loop.**

One cover of the two-torus consists of a four-sheet simultaneous doubling and two identity
tori; the other consists of the three double tori testing the first, second and summed winding
parities. At every base point and for every based path class there exists a bijection between
the two fibers carrying its monodromy permutation to the other. The bijection is allowed to
depend on the loop: this conclusion is not an isomorphism of the two fundamental-group
actions.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The loop-dependent relabeling of this pair is derived here. -/
theorem loopwise {x : UnitAddCircle × UnitAddCircle} (r : Path.Homotopic.Quotient x x) :
    ∃ e : (left ⁻¹' {x}) ≃ (right ⁻¹' {x}), ∀ a,
      e (left_cov.monodromy r a) = right_cov.monodromy r (e a) := by
  obtain ⟨z, rfl⟩ := ontoS x; obtain ⟨c⟩ := r; let v := wind c
  let d := Equiv.ofBijective (corr v) (good v).1
  refine ⟨((leftLabels z).symm.trans d).trans (rightLabels z), ?_⟩
  intro a; obtain ⟨i, rfl⟩ := (leftLabels z).surjective a
  change rightLabels z (d ((leftLabels z).symm (left_cov.monodromy (.mk c) (leftLabels z i)))) =
    right_cov.monodromy (.mk c) (rightLabels z (d ((leftLabels z).symm (leftLabels z i))))
  rw [(transport z c).1, Equiv.symm_apply_apply, Equiv.symm_apply_apply, (transport z c).2]
  exact congrArg (rightLabels z) ((good v).2 i)

private lemma fix_count (v : Parity) : Nat.card {i : LeftSheet // lperm v i = i} =
    if v = 0 then 6 else 2 := by
  rw [Nat.card_eq_fintype_card]; revert v; decide

private def fixedLabels (z : UnitAddCircle × UnitAddCircle)
    (c : Path (doubleBoth z) (doubleBoth z)) :
    {i : LeftSheet // lperm (wind c) i = i} ≃
      {a : left ⁻¹' {doubleBoth z} // left_cov.monodromy (.mk c) a = a} :=
  (leftLabels z).subtypeEquiv fun i ↦ by rw [(transport z c).1, (leftLabels z).injective.eq_iff]

private def closedEquiv {Y : Type*} [TopologicalSpace Y]
    {p : Y → (UnitAddCircle × UnitAddCircle)} (hp : IsCoveringMap p) {x}
    (c : Path x x) :
    {l : C(unitInterval, Y) // p ∘ l = c ∧ l 1 = l 0} ≃
      {a : p ⁻¹' {x} // hp.monodromy (.mk c) a = a} where
  toFun l := ⟨⟨l.val 0, (congrFun l.property.1 0).trans c.source⟩,
    Subtype.ext ((hp.monodromy_eq_apply_one (Γ := l.val)
      l.property.1 rfl).trans l.property.2)⟩
  invFun a := ⟨hp.liftPath c a.val.val (c.source.trans a.val.property.symm), hp.liftPath_lifts ..,
    (congrArg Subtype.val a.property).trans (hp.liftPath_zero ..).symm⟩
  left_inv l :=
    Subtype.ext ((hp.eq_liftPath_iff' (congrFun l.property.1 0).symm).mpr ⟨l.property.1, rfl⟩).symm
  right_inv a :=
    Subtype.ext (Subtype.ext (hp.liftPath_zero c a.val.val (c.source.trans a.val.property.symm)))

/-- **Matching closed lifts of every torus loop.**

For the two six-sheet covers built from the regular Klein-four action plus two fixed sheets
and from the three parity double covers, the number of closed lifts of a parametrized torus
loop is the same. It is six when both coordinate winding numbers are even, and two otherwise.
A lift here is a continuous path projecting to the prescribed loop and ending where it starts,
not a free homotopy class of loops.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The six-or-two formula for this pair is derived here from actual lifts. -/
theorem closed_counts {x : UnitAddCircle × UnitAddCircle} (c : Path x x) :
    Nat.card {l : C(unitInterval, ThreeTori) // left ∘ l = c ∧ l 1 = l 0} =
      (if wind c = 0 then 6 else 2) ∧
    Nat.card {l : C(unitInterval, ThreeTori) // right ∘ l = c ∧ l 1 = l 0} =
      (if wind c = 0 then 6 else 2) := by
  obtain ⟨z, rfl⟩ := ontoS x; let f := fixedLabels z c
  have H := (Nat.card_congr f.symm).trans (fix_count (wind c))
  refine ⟨(Nat.card_congr (closedEquiv left_cov c)).trans H, ?_⟩
  obtain ⟨e, he⟩ := loopwise (.mk c)
  let d := e.subtypeEquiv
    (p := fun a ↦ left_cov.monodromy (.mk c) a = a)
    (q := fun a ↦ right_cov.monodromy (.mk c) a = a)
    (fun a ↦ by rw [← he, e.injective.eq_iff])
  exact (Nat.card_congr ((closedEquiv right_cov c).trans d.symm)).trans H

abbrev Sections (f : ThreeTori → (UnitAddCircle × UnitAddCircle)) :=
  {s : C((UnitAddCircle × UnitAddCircle), ThreeTori) // f ∘ s = id}

private lemma index_const (s : C((UnitAddCircle × UnitAddCircle), ThreeTori))
    (z : UnitAddCircle × UnitAddCircle) : (s z).1 = (s 0).1 :=
  TotallyDisconnectedSpace.eq_of_continuous _ (continuous_fst.comp s.continuous) z 0

private lemma piece_injective
    (f : Fin 3 → (UnitAddCircle × UnitAddCircle) → (UnitAddCircle × UnitAddCircle))
    (cov : ∀ i, IsCoveringMap (f i))
    (s : Sections (fun z ↦ f z.1 z.2)) : Injective (f (s.val 0).1) := by
  let i := (s.val 0).1; let sec (b : UnitAddCircle × UnitAddCircle) := (s.val b).2
  have hs (b : UnitAddCircle × UnitAddCircle) : f i (sec b) = b := by
    have key := congrFun s.property b
    change f (s.val b).1 (s.val b).2 = b at key; rw [index_const] at key; exact key
  have hcomp : f i ∘ (sec ∘ f i) = f i ∘ id := funext fun b ↦ hs _
  have eq := (cov i).eq_of_comp_eq ((continuous_snd.comp s.val.continuous).comp (cov i).continuous)
    continuous_id hcomp (sec 0) (congrArg sec (hs 0))
  exact (show LeftInverse sec (f i) from congrFun eq).injective

private lemma hn : ZMod.toAddCircle (1 : ZMod 2) ≠ 0 :=
  fun eq ↦ (by decide : (1 : ZMod 2) ≠ 0)
    (ZMod.toAddCircle_injective 2 (eq.trans (map_zero _).symm))

private lemma not_sq : ¬Injective doubleBoth := by
  intro h; have e := h (square_shift (1, 0) 0); apply hn; simpa [shift] using congrArg Prod.fst e

private lemma right_not_inj (i : Fin 3) : ¬Injective (rightMap i) := by
  intro h
  let z : UnitAddCircle × UnitAddCircle :=
    if i = 0 then (ZMod.toAddCircle (1 : ZMod 2), 0) else (0, ZMod.toAddCircle (1 : ZMod 2))
  have he : rightMap i z = rightMap i 0 := by
    fin_cases i <;> apply Prod.ext <;> simp [rightMap, z, dbl, twice, shear]
  have hz := h he; fin_cases i
  · exact hn (congrArg Prod.fst hz)
  · exact hn (congrArg Prod.snd hz)
  · exact hn (congrArg Prod.snd hz)

private def sec (b : Bool) : Sections left :=
  ⟨⟨fun z ↦ (if b then 2 else 1, z), continuous_const.prodMk continuous_id⟩,
    by cases b <;> rfl⟩

def leftSections : Bool ≃ Sections left := by
  apply Equiv.ofBijective sec; constructor
  · intro b c h; have e := congrArg (fun s : Sections left ↦ (s.val 0).1) h
    cases b <;> cases c <;> first | rfl | norm_num [sec] at e
  · intro s; have hi : (s.val 0).1 ≠ 0 := by
      intro he; have inj := piece_injective leftMap lc s; rw [he] at inj; exact not_sq inj
    have val (z : UnitAddCircle × UnitAddCircle) : (s.val z).2 = z := by
      have key := congrFun s.property z; change leftMap (s.val z).1 (s.val z).2 = z at key
      simpa [index_const s.val z, leftMap, hi] using key
    have cases' : (s.val 0).1 = 1 ∨ (s.val 0).1 = 2 := by omega
    rcases cases' with e | e
    · exact ⟨false, Subtype.ext (ContinuousMap.ext fun z ↦
        Prod.ext ((index_const _ z).trans e).symm (val z).symm)⟩
    · exact ⟨true, Subtype.ext (ContinuousMap.ext fun z ↦
        Prod.ext ((index_const _ z).trans e).symm (val z).symm)⟩

theorem no_section : IsEmpty (Sections right) :=
  ⟨fun s ↦ right_not_inj _ (piece_injective rightMap rc s)⟩

/-- **Distinct six-sheet torus covers with the same individual loop data.**

For the first cover take simultaneous coordinate doubling and two identity tori. For the
second take the connected double covers for the first, second, and summed winding parities.
The two total spaces are each three disjoint tori, and every loop induces conjugate
permutations. Nevertheless there is no homeomorphism between them commuting with the
projections to the fixed base: the first projection has exactly two continuous sections, and
the second has none.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The obstruction by global sections for this specific pair is derived here. -/
theorem not_equivalent : ¬∃ e : ThreeTori ≃ₜ ThreeTori, right ∘ e = left := by
  rintro ⟨e, he⟩; let s := sec false
  exact no_section.false ⟨⟨e ∘ s.val, e.continuous.comp s.val.continuous⟩,
    funext fun z ↦ (congrFun he _).trans (congrFun s.property z)⟩

theorem degrees (x : UnitAddCircle × UnitAddCircle) :
    Nat.card (left ⁻¹' {x}) = 6 ∧ Nat.card (right ⁻¹' {x}) = 6 := by
  obtain ⟨z, rfl⟩ := ontoS x
  exact ⟨(Nat.card_congr (leftLabels z).symm).trans (by rw [Nat.card_eq_fintype_card]; decide),
    (Nat.card_congr (rightLabels z).symm).trans (by rw [Nat.card_eq_fintype_card]; decide)⟩

theorem wind_axes (a b : ℝ) (i j : ℤ) :
    wind ((AddCircle.zsmulLoop 1 a i).prod (AddCircle.zsmulLoop 1 b j)) =
      ((i : ZMod 2), (j : ZMod 2)) := by
  apply Prod.ext
  · exact congrArg (fun t : ℤ ↦ (t : ZMod 2)) (AddCircle.windingNumber_zsmulLoop (p := 1) a i)
  · exact congrArg (fun t : ℤ ↦ (t : ZMod 2)) (AddCircle.windingNumber_zsmulLoop (p := 1) b j)

private lemma all_wind (x : UnitAddCircle × UnitAddCircle) (v : Parity) :
    ∃ c : Path x x, wind c = v := by
  obtain ⟨a, ha⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective x.1
  obtain ⟨b, hb⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective x.2
  obtain ⟨i, hi⟩ := ZMod.intCast_surjective v.1
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective v.2
  obtain rfl : x = ((a:UnitAddCircle), (b:UnitAddCircle)) := Prod.ext ha.symm hb.symm
  exact ⟨(AddCircle.zsmulLoop 1 a i).prod (AddCircle.zsmulLoop 1 b j),
    (wind_axes ..).trans (Prod.ext hi hj)⟩

/-- **No common relabeling for all loops of two six-sheet covers.**

On the first torus cover, doubling both coordinates together and adjoining two copies of the
identity gives two sheets fixed by every loop. On the second, the three double components test
the first coordinate, the second coordinate, and their sum modulo two. No sheet there is fixed
by all loops. Thus at any chosen base point no single bijection of fibers intertwines all the
monodromies, even though one exists for each individual loop.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The counterexample to exchanging the two quantifiers is derived here. -/
theorem not_simultaneous (x : UnitAddCircle × UnitAddCircle) :
    ¬∃ e : (left ⁻¹' {x}) ≃ (right ⁻¹' {x}),
    ∀ (r : Path.Homotopic.Quotient x x) a,
      e (left_cov.monodromy r a) = right_cov.monodromy r (e a) := by
  rintro ⟨e, he⟩; obtain ⟨z, rfl⟩ := ontoS x
  let a := leftLabels z (.inr false); obtain ⟨j, hj⟩ := (rightLabels z).surjective (e a)
  have never : ∀ j : RightSheet, ∃ v : Parity, rperm v j ≠ j := by decide
  obtain ⟨v, hv⟩ := never j; obtain ⟨c, hc⟩ := all_wind (doubleBoth z) v
  have hl : left_cov.monodromy (.mk c) a = a := (transport z c).1 (.inr false)
  have h := he (.mk c) a; rw [hl, ← hj, (transport z c).2, hc] at h
  exact hv ((rightLabels z).injective h.symm)

theorem degree_six_actions : ∃ (A D : Type) (_ : AddAction Parity A) (_ : AddAction Parity D),
    Nat.card A = 6 ∧ Nat.card D = 6 ∧
    (∀ g : Parity, ∃ e : A ≃ D, ∀ a, e (g +ᵥ a) = g +ᵥ e a) ∧
    ¬ ∃ e : A ≃ D, ∀ (g : Parity) a, e (g +ᵥ a) = g +ᵥ e a := by
  let l : AddAction Parity LeftSheet := {
    vadd := fun g a ↦ lperm g a
    zero_vadd := by decide
    add_vadd := by decide }
  let r : AddAction Parity RightSheet := {
    vadd := fun g a ↦ rperm g a
    zero_vadd := by decide
    add_vadd := by decide }
  refine ⟨LeftSheet, RightSheet, l, r, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · exact fun g ↦ ⟨Equiv.ofBijective _ (good g).1, (good g).2⟩
  · rintro ⟨e, he⟩
    have never : ∀ j : RightSheet, ∃ g : Parity, rperm g j ≠ j := by decide
    obtain ⟨g, hg⟩ := never (e (.inr false))
    exact hg (he g (.inr false)).symm

theorem left_formula (i : Fin 3) (a b : UnitAddCircle) :
    left (i, a, b) = if i = 0 then (2 • a, 2 • b) else (a, b) := by
  fin_cases i <;> rfl

theorem right_formula (i : Fin 3) (a b : UnitAddCircle) :
    right (i, a, b) =
      if i = 0 then (2 • a, b) else if i = 1 then (a, 2 • b) else (a, 2 • b - a) := by
  fin_cases i <;> rfl


theorem lperm_free (v w : Parity) : lperm v (.inl w) = .inl (v + w) := by rfl

theorem lperm_singleton (v : Parity) (b : Bool) : lperm v (.inr b) = .inr b := by rfl

theorem rperm_apply (v : Parity) (j : Fin 3) (b : ZMod 2) :
    rperm v (j, b) = (j, (if j = 0 then v.1 else if j = 1 then v.2 else v.1 + v.2) + b) := by
  rfl

private lemma two_swaps {A : Type*} [Fintype A] [DecidableEq A] (s : Perm A) (h : s ^ 2 = 1)
    (hA : Fintype.card A = 6) (hf : Fintype.card (Function.fixedPoints s) = 2) :
    s.cycleType = {2, 2} := by
  have ht := Perm.cycleType_of_pow_prime_eq_one h
  have f := s.card_fixedPoints
  rw [hf, hA, ht, Multiset.sum_replicate, nsmul_eq_mul] at f
  change 2 = 6 - s.cycleType.card * 2 at f
  have len : s.cycleType.card = 2 := by omega
  rw [ht, len]; rfl

theorem cycle_profile (v : Parity) :
    (lperm v).cycleType = (if v = 0 then 0 else {2, 2}) ∧
    (rperm v).cycleType = (if v = 0 then 0 else {2, 2}) := by
  by_cases hv : v = 0
  · subst v; have hl : lperm 0 = 1 := Equiv.ext (by decide)
    have hr : rperm 0 = 1 := Equiv.ext (by decide)
    simp [hl, hr]
  · rw [ite_eq_right hv]
    have hL : ∀ w i, (lperm w ^ 2) i = i := by decide
    have hR : ∀ w i, (rperm w ^ 2) i = i := by decide
    have hl : lperm v ^ 2 = 1 := Equiv.ext (hL v)
    have hr : rperm v ^ 2 = 1 := Equiv.ext (hR v)
    have a : ∀ w : Parity, w ≠ 0 → Fintype.card (Function.fixedPoints (lperm w)) = 2 := by decide
    have b : ∀ w : Parity, w ≠ 0 → Fintype.card (Function.fixedPoints (rperm w)) = 2 := by decide
    exact ⟨two_swaps _ hl (by decide) (a _ hv), two_swaps _ hr (by decide) (b _ hv)⟩

namespace KleinOrbit

inductive Kind | regular | first | second | diagonal | point
  deriving DecidableEq

open Kind

instance kindFintype : Fintype Kind :=
  ⟨{regular, first, second, Kind.diagonal, point},
    by intro k; cases k <;> decide⟩

abbrev Cell : Kind → Type | regular => Parity | first | second | .diagonal => ZMod 2 | point => Unit

instance cellDecidableEq (k : Kind) : DecidableEq (Cell k) := by
  cases k <;> exact inferInstance

instance cellFintype (k : Kind) : Fintype (Cell k) := by
  cases k <;> exact inferInstance

private def pos : (k : Kind) → Parity → Cell k
  | regular, v => v
  | first, v => v.1
  | second, v => v.2
  | .diagonal, v => v.1 + v.2
  | point, _ => ()

private def rep : (k : Kind) → Cell k → Parity
  | regular, v => v
  | first, a => (a, 0)
  | second, a => (0, a)
  | .diagonal, a => (a, 0)
  | point, _ => 0

def step (k : Kind) (g : Parity) (x : Cell k) := pos k (g + rep k x)

private lemma pos_rep (k : Kind) (x : Cell k) : pos k (rep k x) = x := by decide +revert

private lemma pos_diff (k : Kind) (v w : Parity) :
    pos k v = pos k w ↔ pos k (v - w) = pos k 0 := by decide +revert

private lemma pos_step (k : Kind) (v w : Parity) :
    step k v (pos k w) = pos k (v + w) := by decide +revert

private lemma kernels : ∀ S : Finset Parity,
    (0 : Parity) ∈ S → (∀ g ∈ S, ∀ h ∈ S, g + h ∈ S) →
      ∃ k : Kind, ∀ g, g ∈ S ↔ pos k g = pos k 0 := by decide
variable {A : Type*} [AddAction Parity A]

private lemma orbit_kind (a : A) :
    ∃ k : Kind, ∀ g h : Parity, pos k g = pos k h ↔ g +ᵥ a = h +ᵥ a := by
  classical
  let S := Finset.univ.filter (fun g : Parity ↦ g +ᵥ a = a)
  have mem (g : Parity) : g ∈ S ↔ g +ᵥ a = a := by simp [S]
  obtain ⟨k, hk⟩ := kernels S ((mem 0).mpr (zero_vadd ..))
    (fun g hg h hh ↦ (mem _).mpr (by
      rw [add_vadd, (mem _).mp hh, (mem _).mp hg]))
  refine ⟨k, fun g h ↦ ?_⟩
  rw [pos_diff, ← hk, mem, sub_eq_neg_add]; constructor
  · intro he; have e := congrArg (h +ᵥ ·) he; simpa [← add_vadd] using e
  · intro he; rw [add_vadd, he, neg_vadd_vadd]

abbrev Model (m : Kind → ℕ) := Σ k, Fin (m k) × Cell k

def act {m : Kind → ℕ} (v : Parity) (z : Model m) : Model m := ⟨z.1, z.2.1, step z.1 v z.2.2⟩

def Presents (m : Kind → ℕ) (A : Type*) [AddAction Parity A] :=
  ∃ e : Model m ≃ A, ∀ v z, e (act v z) = v +ᵥ e z

/-- **The five transitive orbit types for actions of the Klein four-group.**

For a finite set acted on by $V=(\mathbb Z/2)^2$, choose a representative of each orbit. The
set is equivariantly bijective to a disjoint union of copies of five models: the regular
four-point orbit, three two-point orbits translated by the first coordinate, second
coordinate, or their sum, and the fixed singleton. Empty multiplicities, including the empty
action, are allowed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The explicit five-type decomposition used for the covering example is derived here using orbit
representatives and stabilizers. -/
theorem presentation (A : Type*) [Finite A] [AddAction Parity A] : ∃ m, Presents m A := by
  classical
  let O := AddAction.orbitRel.Quotient Parity A
  let idx : A → O := Quotient.mk _
  -- Choose a stabilizer type on each actual orbit, then number the orbits of each type.
  choose kind hk using fun i : O ↦ orbit_kind i.out
  let slots (k : Kind) := {i : O // kind i = k}
  let m (k : Kind) := Nat.card (slots k)
  let σ (k : Kind) : Fin (m k) ≃ slots k := (Finite.equivFin _).symm
  let iOf (k : Kind) (j : Fin (m k)) : O := (σ k j).val
  have kOf (k : Kind) (j : Fin (m k)) : kind (iOf k j) = k := (σ k j).property
  let pack (z : Model m) : A := rep z.1 z.2.2 +ᵥ (iOf z.1 z.2.1).out
  have index (i : O) (g : Parity) : idx (g +ᵥ i.out) = i :=
    AddAction.orbitRel.Quotient.quotient_vadd_eq.trans (Quotient.out_eq' i)
  have bij : Bijective pack := by
    constructor
    · rintro ⟨k, j, u⟩ ⟨l, t, v⟩ he
      have hi : iOf k j = iOf l t := (index _ _).symm.trans ((congrArg idx he).trans (index _ _))
      obtain rfl : k = l := (kOf k j).symm.trans ((congrArg kind hi).trans (kOf l t))
      obtain rfl : j = t := (σ k).injective (Subtype.ext hi)
      have eq := (hk (iOf k j) (rep k u) (rep k v)).mpr he
      rw [kOf, pos_rep, pos_rep] at eq; subst v; rfl
    · intro a; let i := idx a; let k := kind i; let j := (σ k).symm ⟨i, rfl⟩
      have hj : iOf k j = i := congrArg Subtype.val ((σ k).apply_symm_apply _)
      have same : idx a = idx i.out := (Quotient.out_eq' i).symm
      obtain ⟨g, hg⟩ := Quotient.exact same
      refine ⟨⟨k, j, pos k g⟩, ?_⟩; change rep k (pos k g) +ᵥ (iOf k j).out = a; rw [hj]
      exact ((hk i _ _).mp (pos_rep k (pos k g))).trans hg
  refine ⟨m, Equiv.ofBijective pack bij, ?_⟩
  rintro g ⟨k, j, u⟩; change rep k (step k g u) +ᵥ (iOf k j).out = g +ᵥ (rep k u +ᵥ (iOf k j).out)
  rw [← add_vadd]; apply (hk _ _ _).mp; rw [kOf, pos_rep]; rfl

private def fixedCells (m : Kind → ℕ) (g : Parity) :
    {z : Model m // act g z = z} ≃
      Σ k, Fin (m k) × {u : Cell k // step k g u = u} where
  toFun := fun ⟨⟨k, j, u⟩, h⟩ ↦ ⟨k, j, ⟨u, congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h).2)⟩⟩
  invFun := fun ⟨k, j, u⟩ ↦ ⟨⟨k, j, u.val⟩, congrArg (fun a ↦ (⟨k, j, a⟩ : Model m)) u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[expose] def marks (m : Kind → ℕ) (g : Parity) :=
  (if g = 0 then 4 * m regular else 0) + (if g.1 = 0 then 2 * m first else 0) +
  (if g.2 = 0 then 2 * m second else 0) + (if g.1 + g.2 = 0 then 2 * m Kind.diagonal else 0)
    + m point

private def weight : Kind → Parity → ℕ
  | regular, g => if g = 0 then 4 else 0
  | first, g => if g.1 = 0 then 2 else 0
  | second, g => if g.2 = 0 then 2 else 0
  | .diagonal, g => if g.1 + g.2 = 0 then 2 else 0
  | point, _ => 1

private lemma weight_spec (k : Kind) (g : Parity) :
    Nat.card {u : Cell k // step k g u = u} = weight k g := by
  rw [Nat.card_eq_fintype_card]; decide +revert

private lemma sumKind (f : Kind → ℕ) :
    ∑ k, f k = f regular + f first + f second + f Kind.diagonal + f point := by
  change ∑ k ∈ ({regular, first, second, Kind.diagonal, point} : Finset Kind), f k = _
  simp [add_assoc]

theorem fixed_model (m : Kind → ℕ) (g : Parity) :
    Nat.card {z : Model m // act g z = z} = marks m g := by
  rw [Nat.card_congr (fixedCells m g), Nat.card_sigma]
  simp only [Nat.card_prod, Nat.card_fin, weight_spec]
  rw [sumKind]; unfold marks
  rcases g with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [weight, Nat.mul_comm]

theorem fixed_of_presents {m : Kind → ℕ} (H : Presents m A) (v : Parity) :
    Nat.card {a : A // v +ᵥ a = a} = marks m v := by
  obtain ⟨e, he⟩ := H
  let h := e.subtypeEquiv (p := fun z ↦ act v z = z)
    (q := fun a ↦ v +ᵥ a = a) (fun z ↦ by rw [← he, e.injective.eq_iff])
  exact (Nat.card_congr h.symm).trans (fixed_model ..)

@[expose] def Relation (m n : Kind → ℕ) := ∃ t : ℤ,
  (m regular : ℤ) - n regular = t ∧ (m first : ℤ) - n first = -t ∧ (m second : ℤ) - n second = -t ∧
  (m Kind.diagonal : ℤ) - n Kind.diagonal = -t ∧ (m point : ℤ) - n point = 2 * t

/-- **The single relation missed by individual Klein-four fixed-point counts.**

Order the five orbit types of the Klein four-group as regular, first-coordinate pair,
second-coordinate pair, sum-coordinate pair, and singleton. Two multiplicity profiles give the
same count of points fixed by each individual group element if and only if their difference is
$t(1,-1,-1,-1,2)$ for an integer $t$. Thus replacing the three different pair orbits by one
regular orbit and two singletons preserves these counts. This concerns element-wise counts,
not fixed points of all subgroups.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The integral kernel computation for the five orbit types is derived here. -/
theorem marks_iff (m n : Kind → ℕ) : (∀ v, marks m v = marks n v) ↔ Relation m n := by
  constructor
  · intro h; have e := h 0; have a := h (0, 1); have b := h (1, 0); have c := h (1, 1)
    change 4 * m regular + 2 * m first + 2 * m second + 2 * m Kind.diagonal + m point =
      4 * n regular + 2 * n first + 2 * n second + 2 * n Kind.diagonal + n point at e
    change 0 + 2 * m first + 0 + 0 + m point = 0 + 2 * n first + 0 + 0 + n point at a
    change 0 + 0 + 2 * m second + 0 + m point = 0 + 0 + 2 * n second + 0 + n point at b
    change 0 + 0 + 0 + 2 * m Kind.diagonal + m point =
      0 + 0 + 0 + 2 * n Kind.diagonal + n point at c
    refine ⟨(m regular : ℤ) - n regular, rfl, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨t, h₀, h₁, h₂, h₃, h₄⟩ v
    have hv : v = 0 ∨ v = (0, 1) ∨ v = (1, 0) ∨ v = (1, 1) := by decide +revert
    rcases hv with rfl | rfl | rfl | rfl <;> simp +decide [marks] <;> omega

theorem small_profile {m n : Kind → ℕ} (h : ∀ v, marks m v = marks n v)
    (small : marks m 0 < 6) : m = n := by
  have H : marks n 0 < 6 := (h 0) ▸ small
  obtain ⟨t, a, b, c, d, e⟩ := (marks_iff m n).mp h
  norm_num [marks] at small H; have ht : t = 0 := by omega
  funext k; cases k <;> omega

/-- **Individual fixed-point counts determine a Klein-four action on fewer than six points.**

Let two finite sets carry actions of the same specified Klein four-group. If they have equal
fixed-point counts for each group element and one set has fewer than six elements, then one
bijection intertwines every group element on the two sets. Equality at the identity ensures
the second set has the same size. Six is sharp for this group, as shown by the regular orbit
with two fixed points versus the three two-point orbits. No minimum over other acting groups
or connected covering spaces is asserted.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The sharp degree bound for this action group is derived here from its orbit multiplicities. -/
theorem small_equiv {A' : Type*} [Finite A] [Finite A'] [AddAction Parity A']
    (small : Nat.card A < 6)
    (h : ∀ v : Parity, Nat.card {a : A // v +ᵥ a = a} = Nat.card {b : A' // v +ᵥ b = b}) :
    ∃ e : A ≃ A', ∀ (v : Parity) a, e (v +ᵥ a) = v +ᵥ e a := by
  obtain ⟨m, hm⟩ := presentation A; obtain ⟨n, hn⟩ := presentation A'
  have eq : ∀ v, marks m v = marks n v := fun v ↦
    (fixed_of_presents hm v).symm.trans ((h v).trans (fixed_of_presents hn v))
  have H := fixed_of_presents hm 0
  have zero : {a : A // (0 : Parity) +ᵥ a = a} ≃ A := Equiv.subtypeUnivEquiv (fun _ ↦ zero_vadd ..)
  obtain rfl := small_profile eq (H ▸ (Nat.card_congr zero).symm ▸ small)
  obtain ⟨e, he⟩ := hm; obtain ⟨f, hf⟩ := hn; refine ⟨e.symm.trans f, ?_⟩
  intro v a
  obtain ⟨i, rfl⟩ := e.surjective a
  simp only [Equiv.trans_apply, ← he, Equiv.symm_apply_apply, hf]

end KleinOrbit

end LoopwiseCover
