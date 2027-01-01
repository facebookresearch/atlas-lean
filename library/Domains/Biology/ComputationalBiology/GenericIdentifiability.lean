/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.KruskalIdentifiability
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Positivity

/-!
# Generic identifiability of latent class models

Group the observed variables into three blocks. For each block, choose a maximal minor
on every set of rows of the required size. Each minor is nonzero at a deterministic
conditional model. Interpolation inside the parameter space produces a single model where
all chosen minors and class proportions are nonzero. Kruskal's theorem then recovers the
three blocks, and marginalization recovers the individual conditional probabilities.
-/

namespace WantedExt.Biology.ComputationalBiology.KruskalIdentifiabilityWanted

noncomputable section

open Finset MvPolynomial

variable {p r : ℕ} {k : Fin p → ℕ}

private abbrev Coord (r : ℕ) (k : Fin p → ℕ) :=
  Fin r ⊕ (Σ j : Fin p, Fin r × Fin (k j))

private abbrev Poly (r : ℕ) (k : Fin p → ℕ) := MvPolynomial (Coord r k) ℝ

private def Witness (q : Poly r k) : Prop :=
  ∃ P : LatentClassParams r p k, eval P.coords q ≠ 0

private def blend (P R : LatentClassParams r p k) (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    LatentClassParams r p k where
  π i := (1 - t) * P.π i + t * R.π i
  M j i u := (1 - t) * P.M j i u + t * R.M j i u
  π_nonneg i := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (P.π_nonneg i))
    (mul_nonneg ht.1.le (R.π_nonneg i))
  π_sum := by simp [sum_add_distrib, ← mul_sum, P.π_sum, R.π_sum]
  M_nonneg j i u := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (P.M_nonneg j i u))
    (mul_nonneg ht.1.le (R.M_nonneg j i u))
  M_sum j i := by simp [sum_add_distrib, ← mul_sum, P.M_sum, R.M_sum]

-- Each factor stays nonzero as a polynomial on the line by evaluation at its own endpoint.
private lemma Witness.mul {q b : Poly r k} (hq : Witness q) (hb : Witness b) :
    Witness (q * b) := by
  obtain ⟨P, hP⟩ := hq
  obtain ⟨R, hR⟩ := hb
  let g (z : Coord r k) : MvPolynomial Unit ℝ :=
    (1 - X ()) * C (P.coords z) + X () * C (R.coords z)
  have ev (f : Poly r k) (x : Unit → ℝ) :
      eval x (bind₁ g f) = eval (fun z => (1 - x ()) * P.coords z + x () * R.coords z) f := by
    change eval₂Hom (RingHom.id ℝ) x (bind₁ g f) = _
    rw [eval₂Hom_bind₁]
    suffices (fun z => eval x (g z)) =
        (fun z => (1 - x ()) * P.coords z + x () * R.coords z) by rw [← this]; rfl
    funext z
    simp [g]
  have hp : bind₁ g q ≠ 0 := by
    intro h
    exact hP (by simpa [h] using (ev q (fun _ => 0)).symm)
  have hr : bind₁ g b ≠ 0 := by
    intro h
    exact hR (by simpa [h] using (ev b (fun _ => 1)).symm)
  by_contra h
  apply mul_ne_zero hp hr
  apply funext_set (fun _ => Set.Ioo 0 1) (fun _ => Set.Ioo_infinite zero_lt_one)
  intro x hx
  let S := blend P R (x ()) (hx () (Set.mem_univ ()))
  have hs : S.coords = fun z => (1 - x ()) * P.coords z + x () * R.coords z := by
    funext z
    cases z <;> rfl
  rw [map_zero, ← map_mul, ev, ← hs]
  exact not_ne_iff.mp (fun hn => h ⟨S, hn⟩)

private lemma witness_prod {ι : Type} (s : Finset ι) (f : ι → Poly r k)
    (P : LatentClassParams r p k) (hf : ∀ i, Witness (f i)) : Witness (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨P, by simp⟩
  | @insert i s hi ih => rw [prod_insert hi]; exact (hf i).mul ih

private def pointMass (hr : 0 < r) (f : (j : Fin p) → Fin r → Fin (k j)) :
    LatentClassParams r p k where
  π _ := (r : ℝ)⁻¹
  M j i u := if f j i = u then 1 else 0
  π_nonneg _ := by positivity
  π_sum := by simp [hr.ne']
  M_nonneg _ _ _ := by split <;> simp
  M_sum _ _ := by simp

private abbrev size (k : Fin p → ℕ) (s : Finset (Fin p)) := ∏ j ∈ s, k j

private def unpack (k : Fin p → ℕ) (s : Finset (Fin p)) :
    Fin (size k s) ≃ ((j : s) → Fin (k j)) :=
  (Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_pi, Fintype.card_fin]
    exact prod_coe_sort s k)).symm

private def block (P : LatentClassParams r p k) (s : Finset (Fin p))
    (i : Fin r) (a : Fin (size k s)) : ℝ :=
  ∏ j : s, P.M j i (unpack k s a j)

private def minor (s : Finset (Fin p)) (t : Finset (Fin r)) (e : t ↪ Fin (size k s)) :
    Poly r k :=
  (Matrix.of fun i l : t =>
    ∏ j : s, (X (.inr ⟨j, i, unpack k s (e l) j⟩) : Poly r k)).det

private lemma eval_minor (P : LatentClassParams r p k) (s : Finset (Fin p))
    (t : Finset (Fin r)) (e : t ↪ Fin (size k s)) :
    eval P.coords (minor s t e) = (Matrix.of fun i l : t => block P s i (e l)).det := by
  rw [minor, RingHom.map_det]
  congr 1
  ext i l
  simp [RingHom.mapMatrix_apply, block, LatentClassParams.coords]

-- Assign the outcomes of the chosen columns to the selected classes.
private lemma witness_minor (hr : 0 < r) (hk : ∀ j, 0 < k j) (s : Finset (Fin p))
    (t : Finset (Fin r)) (e : t ↪ Fin (size k s)) : Witness (minor s t e) := by
  let f (j : Fin p) (i : Fin r) : Fin (k j) :=
    if hj : j ∈ s then
      if hi : i ∈ t then unpack k s (e ⟨i, hi⟩) ⟨j, hj⟩ else ⟨0, hk j⟩
    else ⟨0, hk j⟩
  let P := pointMass hr f
  have hf (j : s) (i : t) : f j i = unpack k s (e i) j := by simp [f]
  have hid : (Matrix.of fun i l : t => block P s i (e l)) = 1 := by
    ext i l
    rw [Matrix.of_apply, Matrix.one_apply]
    by_cases h : i = l
    · subst l
      simp [block, P, pointMass, hf]
    rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ((unpack k s).injective.ne (e.injective.ne h))
    exact prod_eq_zero (mem_univ j) (by simp [P, pointMass, hf, hj])
  exact ⟨P, by rw [eval_minor, hid, Matrix.det_one]; exact one_ne_zero⟩

-- Restricting the selected rows to their chosen columns proves independence.
private lemma block_certificate (hr : 0 < r) (hk : ∀ j, 0 < k j) (s : Finset (Fin p)) :
    ∃ q : Poly r k, Witness q ∧ ∀ P : LatentClassParams r p k, eval P.coords q ≠ 0 →
      ∀ w : Fin r → ℝ, (∀ i, w i ≠ 0) →
        IsKruskalRank (fun i => w i • block P s i) (min r (size k s)) := by
  let T := {t : Finset (Fin r) // t.card = min r (size k s)}
  have he (t : T) : Nonempty (t.val ↪ Fin (size k s)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, t.property, Fintype.card_fin]
    exact min_le_right _ _
  let e (t : T) := Classical.choice (he t)
  let f (t : T) := minor s t.val (e t)
  let P₀ := pointMass (k := k) hr (fun j _ => ⟨0, hk j⟩)
  refine ⟨∏ t, f t, witness_prod univ f P₀ (fun t => witness_minor hr hk s _ (e t)), ?_⟩
  intro P hP w hw
  refine ⟨min_le_left _ _, ?_, ?_⟩
  · intro t ht
    let a : T := ⟨t, ht⟩
    rw [map_prod] at hP
    have h := prod_ne_zero_iff.mp hP a (mem_univ a)
    dsimp only [f] at h
    rw [eval_minor] at h
    have hi : LinearIndependent ℝ (fun i : t => block P s i) :=
      LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ (e a))
        (Matrix.linearIndependent_rows_of_det_ne_zero h)
    exact hi.units_smul (fun i => Units.mk0 (w i) (hw i))
  · intro h
    obtain ⟨t, _, ht⟩ := exists_subset_card_eq
      (show min r (size k s) + 1 ≤ (univ : Finset (Fin r)).card by simpa using h)
    refine ⟨t, ht, fun hi => ?_⟩
    have hd := hi.fintype_card_le_finrank
    rw [Fintype.card_coe, ht, Module.finrank_pi, Fintype.card_fin] at hd
    omega

private lemma block_sum (P : LatentClassParams r p k) (s : Finset (Fin p)) (i : Fin r) :
    ∑ a, block P s i a = 1 := by
  unfold block
  rw [(unpack k s).sum_comp (fun x => ∏ j : s, P.M j i (x j)),
    ← Fintype.prod_sum (fun j : s => P.M j i)]
  simp [P.M_sum]

-- Mark one state of a single variable and sum over all outcomes of the block.
private lemma marginal (P : LatentClassParams r p k) (s : Finset (Fin p)) (i : Fin r)
    (j : s) (a : Fin (k j)) :
    (∑ x, block P s i x * (if unpack k s x j = a then 1 else 0)) = P.M j i a := by
  let mark (l : s) (u : Fin (k l)) : ℝ :=
    if h : l = j then (if h ▸ u = a then 1 else 0) else 1
  let f (l : s) (u : Fin (k l)) := P.M l i u * mark l u
  calc
    _ = ∑ x, ∏ l : s, f l (unpack k s x l) := by
      apply sum_congr rfl
      intro x _
      simp only [f, prod_mul_distrib, block]
      rw [prod_eq_single_of_mem j (mem_univ j) (f := fun l => mark l (unpack k s x l))
        (fun l _ hl => by simp [mark, hl])]
      simp [mark]
    _ = ∏ l : s, ∑ u, f l u := by
      rw [(unpack k s).sum_comp (fun x => ∏ l : s, f l (x l)), Fintype.prod_sum]
    _ = P.M j i a := by
      rw [prod_eq_single_of_mem j (mem_univ j) (fun l _ hl => by simp [f, mark, hl, P.M_sum])]
      simp [f, mark]

private lemma recover {P R : LatentClassParams r p k} {s : Finset (Fin p)} {i l : Fin r}
    (h : ∀ x, block R s i x = block P s l x) {j : Fin p} (hj : j ∈ s) (a : Fin (k j)) :
    R.M j i a = P.M j l a := by
  rw [← marginal R s i ⟨j, hj⟩ a, ← marginal P s l ⟨j, hj⟩ a]
  simp only [h]

private lemma grouped_joint {s t u : Finset (Fin p)} (hst : Disjoint s t)
    (hu : Disjoint (s ∪ t) u) (hall : s ∪ t ∪ u = univ)
    (a : Fin (size k s)) (b : Fin (size k t)) (c : Fin (size k u)) :
    ∃ x : (j : Fin p) → Fin (k j), ∀ P : LatentClassParams r p k,
      P.joint x = tensorEntry (fun i => P.π i • block P s i) (block P t) (block P u) a b c := by
  have cover (j : Fin p) : j ∈ s ∪ t ∪ u := hall.symm ▸ mem_univ j
  let x (j : Fin p) : Fin (k j) :=
    if hj : j ∈ s then unpack k s a ⟨j, hj⟩
    else if hl : j ∈ t then unpack k t b ⟨j, hl⟩
    else unpack k u c ⟨j, by simpa [hj, hl] using cover j⟩
  have xs (j : s) : x j = unpack k s a j := by simp [x]
  have xt (j : t) : x j = unpack k t b j := by
    have h : j.val ∉ s := fun h => disjoint_left.mp hst h j.property
    simp [x, h]
  have xu (j : u) : x j = unpack k u c j := by
    have h : j.val ∉ s ∪ t := fun h => disjoint_left.mp hu h j.property
    rw [mem_union, not_or] at h
    simp [x, h.1, h.2]
  refine ⟨x, fun P => sum_congr rfl ?_⟩
  intro i _
  change P.π i * (∏ j, P.M j i (x j)) = P.π i * block P s i a * block P t i b * block P u i c
  rw [← hall, prod_union hu, prod_union hst,
    ← prod_coe_sort s, ← prod_coe_sort t, ← prod_coe_sort u]
  simp only [xs, xt, xu, block, mul_assoc]

private lemma recover_scale {s : Finset (Fin p)} {P R : LatentClassParams r p k}
    {i l : Fin r} {d : ℝ} (h : ∀ a, block R s i a = d * block P s l a) : d = 1 := by
  have hs := sum_congr (s₁ := univ) rfl (fun x _ => h x)
  rwa [block_sum, ← mul_sum, block_sum, mul_one, eq_comm] at hs

private lemma identify {s t u : Finset (Fin p)} (hst : Disjoint s t)
    (hu : Disjoint (s ∪ t) u) (hall : s ∪ t ∪ u = univ)
    (hrank : 2 * r + 2 ≤ min r (size k s) + min r (size k t) + min r (size k u))
    (P : LatentClassParams r p k) (hπ : ∀ i, P.π i ≠ 0)
    (hs : IsKruskalRank (fun i => P.π i • block P s i) (min r (size k s)))
    (ht : IsKruskalRank (block P t) (min r (size k t)))
    (hv : IsKruskalRank (block P u) (min r (size k u))) : P.IsIdentifiableAt := by
  intro R hR
  obtain ⟨σ, d, e, f, hdef, h⟩ := kruskal_theorem _ _ _ hs ht hv hrank
    (fun i => R.π i • block R s i) (block R t) (block R u) (by
      intro a b c
      obtain ⟨x, hx⟩ := grouped_joint (r := r) hst hu hall a b c
      rw [← hx, ← hx, hR])
  refine ⟨σ, fun i => ?_⟩
  obtain ⟨ha, hb, hc⟩ := h i
  have he := recover_scale hb
  have hf := recover_scale hc
  have hd : d i = 1 := by simpa [he, hf] using hdef i
  simp only [Pi.smul_apply, smul_eq_mul, hd, he, hf, one_mul] at ha hb hc
  have hπ' : R.π i = P.π (σ i) := by
    simpa only [← mul_sum, block_sum, mul_one] using
      sum_congr (s₁ := univ) rfl (fun x _ => ha x)
  rw [hπ'] at ha
  refine ⟨hπ', fun j y => ?_⟩
  have hj : j ∈ s ∪ t ∪ u := hall.symm ▸ mem_univ j
  simp only [mem_union] at hj
  rcases hj with (hj | hj) | hj
  · exact recover (fun x => mul_left_cancel₀ (hπ _) (ha x)) hj y
  · exact recover hb hj y
  · exact recover hc hj y

/-- **Generic identifiability of latent class models.** For a partition of the observed
variables into three nonempty blocks satisfying the Kruskal inequality, some polynomial
in the model coordinates is nonzero at a parameter point and guarantees identifiability
up to a single permutation of classes wherever it is nonzero. The nonemptiness assumptions
record the partition convention explicitly, although the inequality already excludes
a block of size one in the outcome space, including the empty product.

Source: [E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent
structure models with many observed variables* (Theorem 4 and its proof)][allman2009identifiability]
(not read; unverified). -/
public theorem generic_identifiable (r : ℕ) (k : Fin p → ℕ) (s t u : Finset (Fin p))
    (_hs : s.Nonempty) (_ht : t.Nonempty) (_hu : u.Nonempty)
    (hst : Disjoint s t) (hu : Disjoint (s ∪ t) u) (hall : s ∪ t ∪ u = univ)
    (hrank : 2 * r + 2 ≤
      min r (∏ j ∈ s, k j) + min r (∏ j ∈ t, k j) + min r (∏ j ∈ u, k j)) :
    ∃ Q : MvPolynomial (Fin r ⊕ (Σ j : Fin p, Fin r × Fin (k j))) ℝ,
      (∃ P : LatentClassParams r p k, eval P.coords Q ≠ 0) ∧
      ∀ P : LatentClassParams r p k, eval P.coords Q ≠ 0 → P.IsIdentifiableAt := by
  have hr : 0 < r := by omega
  have hk (j : Fin p) : 0 < k j := by
    have hj : j ∈ s ∪ t ∪ u := hall.symm ▸ mem_univ j
    simp only [mem_union] at hj
    apply Nat.pos_of_ne_zero
    rcases hj with (hj | hj) | hj
    · exact prod_ne_zero_iff.mp (show (∏ l ∈ s, k l) ≠ 0 by omega) j hj
    · exact prod_ne_zero_iff.mp (show (∏ l ∈ t, k l) ≠ 0 by omega) j hj
    · exact prod_ne_zero_iff.mp (show (∏ l ∈ u, k l) ≠ 0 by omega) j hj
  obtain ⟨a, ha, hs⟩ := block_certificate hr hk s
  obtain ⟨b, hb, ht⟩ := block_certificate hr hk t
  obtain ⟨c, hc, hv⟩ := block_certificate hr hk u
  let weights : Poly r k := ∏ i : Fin r, X (.inl i)
  have hw : Witness weights := by
    refine ⟨pointMass (k := k) hr (fun j _ => ⟨0, hk j⟩), ?_⟩
    simp [weights, LatentClassParams.coords, pointMass, hr.ne']
  refine ⟨weights * a * b * c, ((hw.mul ha).mul hb).mul hc, ?_⟩
  intro P hP
  simp only [map_mul, mul_ne_zero_iff] at hP
  obtain ⟨⟨⟨hπ, h₁⟩, h₂⟩, h₃⟩ := hP
  have hp (i : Fin r) : P.π i ≠ 0 := by
    rw [show weights = ∏ i : Fin r, (X (.inl i) : Poly r k) from rfl, map_prod] at hπ
    simpa [LatentClassParams.coords] using prod_ne_zero_iff.mp hπ i (mem_univ i)
  apply identify hst hu hall hrank P hp (hs P h₁ P.π hp)
  · simpa using ht P h₂ (fun _ => 1) (fun _ => one_ne_zero)
  · simpa using hv P h₃ (fun _ => 1) (fun _ => one_ne_zero)

end

end WantedExt.Biology.ComputationalBiology.KruskalIdentifiabilityWanted
