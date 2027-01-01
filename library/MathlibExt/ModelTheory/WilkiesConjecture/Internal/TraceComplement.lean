/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.WilkiesConjecture.Internal.Crossings

/-!
# Finite traces of complements of existential sets
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter Topology MeasureTheory

noncomputable section

variable {ι : Type} {n d : ℕ} {s : Finset (Fin (n + 1))} {G : (ι → ℝ) → Vec (n + 1) → Vec n}
  {H : (ι → ℝ) → Vec (n + 1) → ℝ} {R δ : (ι → ℝ) → ℝ}

-- The augmented determinant is a family with the same exponential variables as the system.
private theorem aug_family (i : Fin n) (hG : ∀ j, Family s fun a x => G a x j) :
    Family s fun a x => augDet i (G a) x := by
  let A := fun a x => LinearMap.toMatrix' (augLinear i (G a) x).toLinearMap
  have he : ∀ a x, augDet i (G a) x = (A a x).det := fun a x =>
    (LinearMap.det_toMatrix' (augLinear i (G a) x).toLinearMap).symm
  simp_rw [he]; apply Family.det; intro j k
  let v : Vec (n + 1) := Pi.single k 1
  change Family s fun a x => augLinear i (G a) x v j
  cases j using Fin.cases with
  | zero =>
    simp only [aug_apply, Fin.cons_zero]
    exact (Family.const _).sub ((Family.proj 0).mul (.const _))
  | succ j =>
    have hd : ∀ a, Differentiable ℝ (G a) := fun a => differentiable_pi.mpr fun j => (hG j).diff a
    simp only [aug_apply, Fin.cons_succ]
    simpa only [fderiv_coord (hd _)] using (hG j).direction v

-- The guard is a family with the same exponential variables as the system.
private theorem sweepGuard_family (i : Fin n) (hG : ∀ j, Family s fun a x => G a x j)
    (hR : Expr R) :
    Family s fun a => sweepGuard i (G a) (R a) := by
  unfold sweepGuard sumSq; apply Family.mul _ ((aug_family i hG).pow 2)
  apply (Family.param hR).sub
  apply Family.sum; intro j; exact (Family.proj j).pow 2

-- The square boundary system is a family with the same exponential variables as the system and the
-- guard.
private theorem edge_family (hG : ∀ j, Family s fun a x => G a x j) (hH : Family s H) (hδ : Expr δ)
    (j : Fin (n + 1)) : Family s fun a x => edge (G a) (H a) (δ a) x j := by
  cases j using Fin.cases with
  | zero => exact hH.sub (.param hδ)
  | succ j => simp only [edge, Fin.cons_succ]; exact hG j

-- For a family with finitely many crossings at every parameter and a finite sample of parameters,
-- one radius and one positive level put every crossing at the sampled parameters strictly inside
-- the guard and make every point of the regular locus at that level of the guard transverse there.
private theorem choose_sweepGuard (i : Fin n) (hG : ∀ j, Family s fun a x => G a x j)
    {A : Set (ι → ℝ)} (ha : A.Finite) (hf : ∀ a, (crossings i (G a)).Finite) :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ a ∈ A,
      (∀ z ∈ crossings i (G a), δ < sweepGuard i (G a) R z) ∧
      ∀ z ∈ locus i (G a), sweepGuard i (G a) R z = δ → rate i (G a) (sweepGuard i
          (G a) R) z ≠ 0 := by
  obtain ⟨M, hM⟩ := ((ha.biUnion (fun a _ => hf a)).image sumSq).bddAbove
  let R := M + 1
  let H := fun a => sweepGuard i (G a) R
  have hd : ∀ a, Differentiable ℝ (H a) := fun a => (sweepGuard_family i hG (.const R)).diff a
  obtain ⟨d, hcost⟩ := system_bound hG
  have hb : ∀ a ∈ A, ∀ z ∈ crossings i (G a), 0 < H a z := by
    intro a h z hz
    have hm : sumSq z ≤ M := hM (mem_image_of_mem _ (mem_biUnion h hz))
    exact mul_pos (sub_pos.mpr (lt_add_of_le_of_pos hm one_pos)) (sq_pos_of_ne_zero hz.1.2)
  have hs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a ∈ A, ∀ z ∈ crossings i (G a), δ < H a z :=
    ha.eventually_all.mpr fun a h => (hf a).eventually_all.mpr fun z hz =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (hb a h z hz))
  let bad := fun a => H a '' {z ∈ locus i (G a) | rate i (G a) (H a) z = 0}
  have hn : volume (⋃ a ∈ A, bad a) = 0 := (measure_biUnion_null_iff ha.countable).mpr
    fun a _ => sweep_sard i (hcost a) (hd a)
  obtain ⟨b, hb, hsub⟩ := (nhdsGT_basis _).mem_iff.mp hs
  have hn' : ¬ Ioo (0 : ℝ) b ⊆ ⋃ a ∈ A, bad a := fun h =>
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hb)).ne' (measure_mono_null h hn)
  obtain ⟨δ, hδ, he⟩ := not_subset.mp hn'
  exact ⟨R, δ, hδ.1, fun a h => ⟨hsub hδ a h, fun z hz hz' hr =>
    he (mem_biUnion h ⟨z, ⟨hz, hr⟩, hz'⟩)⟩⟩

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {ι κ : Type} {n m : ℕ} {s : Finset (Fin (n + 1))} {G : (ι → ℝ) → Vec (n + 1) → Vec n}
  {H : (ι → ℝ) → Vec (n + 1) → ℝ} {δ : (ι → ℝ) → ℝ}

private theorem derivative_expr {s : Finset (Fin m)} {f : (ι → ℝ) → Vec m → ℝ}
    (hf : Family s f) (σ : ι → κ) (τ υ : Fin m → κ) :
    Expr fun z : κ → ℝ => fderiv ℝ (f (z ∘ σ)) (z ∘ τ) (z ∘ υ) := by
  have he : ∀ (L : Vec m →L[ℝ] ℝ) (v : Vec m), L v = ∑ j, v j * L (Pi.single j 1) := by
    intro L v
    have hv : ∑ j, v j • (Pi.single j 1 : Vec m) = v := by
      funext i; simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    exact (congrArg L hv.symm).trans (by rw [map_sum]; simp only [map_smul, smul_eq_mul])
  have heq : (fun z : κ → ℝ => fderiv ℝ (f (z ∘ σ)) (z ∘ τ) (z ∘ υ)) =
      fun z => ∑ j, z (υ j) * fderiv ℝ (f (z ∘ σ)) (z ∘ τ) (Pi.single j 1) :=
    funext fun z => he _ (z ∘ υ)
  rw [heq]
  apply Expr.sum; intro j
  exact (Expr.coord (υ j)).mul ((hf.direction _).eval σ τ)

private def tangent (i : Fin n) (G : Vec (n + 1) → Vec n) (x v : Vec (n + 1)) :=
  v 0 - x 0 * v i.succ = Real.exp (x i.succ) ∧ fderiv ℝ G x v = 0

private theorem tangent_cert (i : Fin n) (hG : ∀ j, Family s fun a x => G a x j)
    (σ : ι → κ) (τ υ : Fin (n + 1) → κ) :
    Cert fun z : κ → ℝ => tangent i (G (z ∘ σ)) (z ∘ τ) (z ∘ υ) := by
  unfold tangent; apply Cert.and
  · exact ((Expr.coord (υ 0)).sub ((Expr.coord (τ 0)).mul (.coord (υ i.succ)))).eq (.exp (τ i.succ))
  · have hd : ∀ a, Differentiable ℝ (G a) := fun a => differentiable_pi.mpr fun j => (hG j).diff a
    simp only [funext_iff, Pi.zero_apply]
    apply Cert.all; intro j
    simpa only [fderiv_coord (hd _)] using (derivative_expr (hG j) σ τ υ).eq (.const 0)

-- The regular points above level one with the required orientation.
private def oriented (i : Fin n) (G : Vec (n + 1) → Vec n) (H : Vec (n + 1) → ℝ) (c : ℝ) :=
  {x | augDet i G x ≠ 0 ∧ 1 < level i x ∧ 0 < c * rate i G H x}

private theorem oriented_iff (i : Fin n) (c : ℝ) {G : Vec (n + 1) → Vec n}
    {H : Vec (n + 1) → ℝ} (hG : Differentiable ℝ G) (x : Vec (n + 1)) :
    (x ∈ oriented i G H c ↔ augDet i G x ≠ 0 ∧ Real.exp (x i.succ) < x 0 ∧
      ∃ v, tangent i G x v ∧ 0 < c * fderiv ℝ H x v) ∧
    (x ∉ oriented i G H c ↔ augDet i G x = 0 ∨ x 0 ≤ Real.exp (x i.succ) ∨
      ∃ v, tangent i G x v ∧ c * fderiv ℝ H x v ≤ 0) := by
  have hl : 1 < level i x ↔ Real.exp (x i.succ) < x 0 := by
    rw [level, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _), one_mul]
  by_cases h : augDet i G x = 0
  · simp [oriented, h]
  have hv : ∀ v, tangent i G x v ↔ v = velocity (sweep i G) (axis n 1) x :=
    fun v => (velocity_iff i hG h v).symm
  simp only [oriented, mem_ofPred_eq, h, ne_eq, not_false_eq_true, true_and, false_or, hl, hv, rate,
    exists_eq_left, not_and_or, not_lt, and_self]

-- The two truth values of the orientation test have existential certificates.
private theorem oriented_decision (i : Fin n) (c : ℝ) (hG : ∀ j, Family s fun a x => G a x j)
    (hH : Family s H) : Decision fun z : ι ⊕ Fin (n + 1) → ℝ =>
      z ∘ Sum.inr ∈ oriented i (G (z ∘ Sum.inl)) (H (z ∘ Sum.inl)) c := by
  let E := ι ⊕ Fin (n + 1)
  let σ := fun j : ι => (Sum.inl (Sum.inl j) : E ⊕ Fin (n + 1))
  let τ := fun j : Fin (n + 1) => (Sum.inl (Sum.inr j) : E ⊕ Fin (n + 1))
  have hg : ∀ a, Differentiable ℝ (G a) := fun a => differentiable_pi.mpr fun j => (hG j).diff a
  have ht := tangent_cert i hG σ τ Sum.inr
  have hd := (Expr.const c).mul (derivative_expr hH σ τ Sum.inr)
  have ha := (aug_family i hG).eval Sum.inl (Sum.inr : Fin (n + 1) → E)
  have he := Expr.exp (Sum.inr i.succ : E)
  have hx := Expr.coord (Sum.inr 0 : E)
  constructor
  · apply Cert.congr _ (fun z => (oriented_iff i c (H :=
    H (z ∘ Sum.inl)) (hg _) (z ∘ Sum.inr)).1.symm)
    apply (ha.ne (.const 0)).and; apply (he.lt hx).and; apply Cert.witness
    exact ht.and ((Expr.const 0).lt hd)
  · apply Cert.congr _ (fun z => (oriented_iff i c (H :=
    H (z ∘ Sum.inl)) (hg _) (z ∘ Sum.inr)).2.symm)
    apply (ha.eq (.const 0)).or; apply (hx.le he).or; apply Cert.witness
    exact ht.and (hd.le (.const 0))

-- For differentiable `G` and `H`, the oriented hits are exactly the marked simple zeros of the
-- boundary system.
private theorem hits_eq (i : Fin n) (c : ℝ) {G : Vec (n + 1) → Vec n} {H : Vec (n + 1) → ℝ}
    (hG : Differentiable ℝ G) (hH : Differentiable ℝ H) (δ : ℝ) :
    hits i G H δ c = SimpleZeros (edge G H δ) ∩ oriented i G H c := by
  ext x; constructor
  · intro hx; exact ⟨hit_simple i hG hH c hx, hx.1.2, hx.2.1, hx.2.2.2⟩
  · rintro ⟨⟨he, _⟩, h₁, h₂, h₃⟩
    have hg : G x = 0 := by
      simpa only [edge, Fin.tail_cons, show drop (0 : Vec
          (n + 1)) = 0 from rfl] using congrArg drop he
    exact ⟨⟨hg, h₁⟩, h₂, sub_eq_zero.mp (congrFun he 0), h₃⟩

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {ι : Type} [Finite ι] {n r : ℕ} {s : Finset (Fin (n + 1))}
  {G : (ι → ℝ) → Vec (n + 1) → Vec n} {H : (ι → ℝ) → Vec (n + 1) → ℝ} {δ : (ι → ℝ) → ℝ}

private theorem counts_of_hits (i : Fin n) (h : RootTrace r) (hs : s.card = r)
    (hG : ∀ j, Family s fun a x => G a x j) (hH : Family s H) (hδ : Expr δ) (c : ℝ) :
    Counted (fun a => hits i (G a) (H a) (δ a) c) ∧
      ∃ N : ℕ, ∀ a, (hits i (G a) (H a) (δ a) c).Finite ∧ (hits i (G a) (H a)
          (δ a) c).ncard ≤ N := by
  let F := fun a => edge (G a) (H a) (δ a)
  have hf : ∀ j, Family s fun a x => F a x j := edge_family hG hH hδ
  have hc := marked_roots hf (h hs F hf) (T := fun a => oriented i (G a) (H a) c)
    (oriented_decision i c hG hH)
  have he : ∀ a, hits i (G a) (H a) (δ a) c = SimpleZeros (F a) ∩ oriented i (G a) (H a) c :=
    fun a => hits_eq i c (differentiable_pi.mpr fun j => (hG j).diff a) (hH.diff a) (δ a)
  obtain ⟨N, hN⟩ := family_finite hf
  constructor
  · simp_rw [he]; exact hc
  · refine ⟨N, fun a => ?_⟩
    rw [he]
    exact ⟨(hN a).1.inter_of_left _, (ncard_le_ncard inter_subset_left (hN a).1).trans (hN a).2⟩

private theorem lift_counted (i : Fin n) (h : RootTrace r) (hs : s.card = r)
    (hG : ∀ j, Family s fun a x => G a x j)
    (hf : ∀ a, (SimpleZeros (G a ∘ liftExp i)).Finite) :
    Counted fun a => SimpleZeros (G a ∘ liftExp i) := by
  intro k
  let E := ι ⊕ Fin 2
  let U := fun a : E → ℝ => G (a ∘ Sum.inl)
  let H := fun a : E → ℝ => sweepGuard i (U a) (a (.inr 0))
  let δ := fun a : E → ℝ => a (.inr 1)
  have hU : ∀ j, Family s fun a x => U a x j := fun j => (hG j).rename Sum.inl
  have hH : Family s H := sweepGuard_family i hU (Expr.coord _)
  have hδ : Expr δ := Expr.coord _
  obtain ⟨h₁, N, hN⟩ := counts_of_hits i h hs hU hH hδ 1
  have h₂ := (counts_of_hits i h hs hU hH hδ (-1)).1
  have ht := counted_difference h₂ h₁ (fun a => (hN a).2) k
  obtain ⟨d, hd⟩ := system_bound hG
  have hb : ∀ a, BijOn (liftExp i) (SimpleZeros (G a ∘ liftExp i)) (crossings i (G a)) :=
    fun a => lift_bij i (differentiable_pi.mpr fun j => (hd a j).diff)
  have hfin : ∀ a, (crossings i (G a)).Finite := fun a =>
    (hb a).image_eq ▸ (hf a).image (liftExp i)
  apply trace_flatten ht
  intro A ha
  obtain ⟨R, t, ht, hgood⟩ := choose_sweepGuard i hG ha hfin
  refine ⟨![R, t], fun a hA => ?_⟩
  let u : E → ℝ := Sum.elim a ![R, t]
  have he := crossing_count i (hd a) (hH.diff u) (hgood a hA).1 (hgood a hA).2
    (region_compact i (hd a) R ht) (hfin a) (hN u).1
  change (SimpleZeros (G a ∘ liftExp i)).ncard = k ↔
    (hits i (G a) (H u) t (-1)).ncard = k + (hits i (G a) (H u) t 1).ncard
  rw [he, (hb a).ncard_eq, Nat.add_right_cancel_iff]

-- `RootTrace r` implies `RootTrace (r + 1)`.
private theorem lift_root_trace (r : ℕ) (h : RootTrace r) : RootTrace (r + 1) := by
  intro ι inst n s hs F hF
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  choose g hg he using fun j => (hF j).remove i
  let G := fun a x j => g j a x
  have hcomp : F = fun a => G a ∘ liftExp i := funext fun a => funext fun x =>
    funext fun j => (he j a x).symm
  obtain ⟨N, hN⟩ := family_finite hF
  rw [hcomp] at hN ⊢
  exact lift_counted (G := G) i h (s := shift (s.erase i))
    (by rw [card_shift, Finset.card_erase_of_mem hi, hs, Nat.add_sub_cancel]) hg (fun a => (hN a).1)

-- In finitely many variables, the complement of every exp-existential set has finite traces.
theorem traceComplement : TraceComplement :=
  traceComplement_of_rootTrace (Nat.rec polynomial_root_trace lift_root_trace)

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal
