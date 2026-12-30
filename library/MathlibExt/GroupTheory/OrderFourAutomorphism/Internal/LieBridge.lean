/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.AssociatedLieRingBrackets
public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.GradedClass
public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.GaussianExtension

/-!
# From the graded Lie ring back to the group

Let `D` be a finite group of class at most `c` with an automorphism `σ`. In the Gaussian extension
of the Lie ring `GrLie D`, the weight spaces of `σ` and the elements `V₁ σ`, `V₃ σ` of degree one
and weights `1`, `-1` satisfy the conditions of `GradedLieRing` (`setting`). If `D` has odd order
and `σ²` inverts `D / [D, D]`, every element of degree one is a sum of elements of `V₁ σ` and `V₃ σ`
(`mem_V₁_sup_V₃`).

Keep these hypotheses on `D` and `σ`, let `r ≥ 49`, and let `Jc` be a subgroup of the Gaussian
extension whose elements are killed by any `r` letters from `V₁ σ` and `V₃ σ`. If `V₁ σ` and `V₃ σ`
satisfy `Stable` and, modulo `Jc`, `StableFour`, at the two indices given in
`lowerCentralSeries_eq_bot_of_stable`, which depend on `c`, `r` and the number of fixed points of
`σ`, then `D` has class at most `4 r + 12`. For a finite nilpotent group `G` of odd order such that
`σ²` inverts `G / [G, G]`, it is enough that these hypotheses hold for the automorphism of
`G / γ_{4r+14}(G)` induced by `σ`, with `c = 4 r + 13` (`lowerCentralSeries_eq_bot_of_stable'`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.LieBridge

open Subgroup AssociatedLieRing GradedLieRing GaussianExtension
open scoped commutatorElement

variable {D : Type*} [Group D]

/-- The subgroup of the elements of degree one of `GrLie D`: the symbols of degree one. -/
def deg1 : AddSubgroup (GrLie D) where
  carrier := Set.range sym1
  zero_mem' := ⟨1, sym_eq_zero _ (one_mem _)⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, sym_mul _ _⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    refine ⟨x⁻¹, eq_neg_of_add_eq_zero_left ?_⟩
    have h1 := sym_mul (i := 1) (mem_wt_one x⁻¹) (mem_wt_one x)
    change sym 1 x⁻¹ (mem_wt_one _) + sym 1 x (mem_wt_one _) = 0
    rw [← h1]
    exact sym_eq_zero _ (by rw [inv_mul_cancel]; exact one_mem _)

/-- The subgroup of the elements of `GrLie D` killed by any `n` letters of degree one. -/
private def kill (n : ℕ) : AddSubgroup (GrLie D) :=
  killedSub {z | z ∈ (deg1 : AddSubgroup (GrLie D))} n

/-- If `D` has class at most `c`, every element of `GrLie D` is killed by any `n ≥ c + 1` letters of
degree one. -/
private theorem kill_eq_top {c n : ℕ} (hc : (⊤ : Subgroup D).lowerCentralSeries c = ⊥)
    (hn : c + 1 ≤ n) :
    kill (D := D) n = ⊤ := by
  suffices h : ∀ a, a ∈ kill (D := D) n from top_unique fun a _ => h a
  intro a
  induction a using induction_sym with
  | h0 => exact zero_mem _
  | ha a b ha hb => exact add_mem ha hb
  | hs i x hx =>
    intro l hl hlen
    have key : ∀ l : List (GrLie D), (∀ z ∈ l, z ∈ (deg1 : AddSubgroup (GrLie D))) →
        ∃ w hw, br (sym i x hx) l = sym (i + l.length) w hw := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨x, hx, rfl⟩
      | cons z l ih =>
        intro hl
        obtain ⟨w, hw, h1⟩ := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
        obtain ⟨y, hy⟩ : ∃ y, sym1 y = z := hl z List.mem_cons_self
        subst hy
        refine ⟨⁅w, y⁆, commutator_mem_wt (j := 1) hw (mem_wt_one y), ?_⟩
        change ⁅br (sym i x hx) l, sym1 y⁆ = _
        rw [h1]
        exact lie_sym hw (mem_wt_one y)
    obtain ⟨w, hw, h1⟩ := key l hl
    rw [h1]
    refine sym_eq_zero _ ?_
    have h2 : w ∈ wt D (c + 1) := wt_anti (by omega) hw
    have h3 : w = 1 := by
      have h4 : w ∈ (⊤ : Subgroup D).lowerCentralSeries c := h2
      rwa [hc, mem_bot] at h4
    rw [h3]
    exact one_mem _

/-- The subgroup of the elements of the Gaussian extension with both components of degree one. -/
def cxDeg1 : AddSubgroup (Cx (GrLie D)) where
  carrier := {u | re u ∈ (deg1 : AddSubgroup (GrLie D)) ∧ im u ∈ (deg1 : AddSubgroup (GrLie D))}
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  neg_mem' ha := ⟨neg_mem ha.1, neg_mem ha.2⟩

/-- **Brackets beyond the class vanish in the Gaussian extension.** If `D` has class at most `c`,
the iterated bracket of any element with at least `c + 1` letters of degree one is zero. -/
private theorem cx_br_eq_zero {c : ℕ} (hc : (⊤ : Subgroup D).lowerCentralSeries c = ⊥)
    (u : Cx (GrLie D))
    (l : List (Cx (GrLie D))) (hl : ∀ z ∈ l, z ∈ (cxDeg1 : AddSubgroup (Cx (GrLie D))))
    (hn : c + 1 ≤ l.length) : br u l = 0 := by
  have step : ∀ (k : ℕ) (l : List (Cx (GrLie D))),
      (∀ z ∈ l, z ∈ (cxDeg1 : AddSubgroup (Cx (GrLie D)))) → ∀ u : Cx (GrLie D),
        re u ∈ kill (D := D) (k + l.length) → im u ∈ kill (D := D) (k + l.length) →
          re (br u l) ∈ kill (D := D) k ∧ im (br u l) ∈ kill (D := D) k := by
    intro k l
    induction l generalizing k with
    | nil => exact fun _ u h1 h2 => ⟨h1, h2⟩
    | cons z l ih =>
      intro hl u h1 h2
      have hz := hl z List.mem_cons_self
      rw [List.length_cons, show k + (l.length + 1) = k + 1 + l.length by omega] at h1 h2
      obtain ⟨h3, h4⟩ := ih (k + 1) (fun z hz => hl z (List.mem_cons_of_mem _ hz)) u h1 h2
      have hk : ∀ a ∈ kill (D := D) (k + 1), ∀ p ∈ (deg1 : AddSubgroup (GrLie D)),
          ⁅a, p⁆ ∈ kill (D := D) k := fun a ha p hp => Killed.lie ha hp
      change re ⁅br u l, z⁆ ∈ kill k ∧ im ⁅br u l, z⁆ ∈ kill k
      rw [re_lie, im_lie]
      exact ⟨sub_mem (hk _ h3 _ hz.1) (hk _ h4 _ hz.2), add_mem (hk _ h3 _ hz.2) (hk _ h4 _ hz.1)⟩
  have ht := kill_eq_top (D := D) hc hn
  obtain ⟨h1, h2⟩ := step 0 l hl u (by rw [zero_add, ht]; exact AddSubgroup.mem_top _)
    (by rw [zero_add, ht]; exact AddSubgroup.mem_top _)
  exact ext (h1 [] (by simp) rfl) (h2 [] (by simp) rfl)

private theorem sym_pow {i : ℕ} {x : D} (hx : x ∈ wt D i) (k : ℕ) :
    sym i (x ^ k) (pow_mem hx k) = k • sym i x hx := by
  induction k with
  | zero => rw [zero_smul]; exact sym_eq_zero _ (by rw [pow_zero]; exact one_mem _)
  | succ k ih => rw [succ_nsmul, ← ih, ← sym_mul]; exact sym_congr rfl _ _ (by rw [pow_succ])

/-- The natural number `Nat.card D` kills the Lie ring `GrLie D`. -/
private theorem card_nsmul_grLie (a : GrLie D) : Nat.card D • a = 0 := by
  induction a using induction_sym with
  | h0 => exact smul_zero _
  | ha a b ha hb => rw [smul_add, ha, hb, add_zero]
  | hs i x hx =>
    rw [← sym_pow hx]
    exact sym_eq_zero _ (by rw [pow_card_eq_one']; exact one_mem _)

/-- The natural number `Nat.card D` kills the Gaussian extension of the Lie ring of `D`. -/
theorem card_nsmul_cx (u : Cx (GrLie D)) : Nat.card D • u = 0 :=
  ext ((Prod.smul_fst _ (show GrLie D × GrLie D from u)).trans (card_nsmul_grLie _))
    ((Prod.smul_snd _ (show GrLie D × GrLie D from u)).trans (card_nsmul_grLie _))

variable (D) in
/-- Multiplication by `(Nat.card D + 1) / 2` on the Gaussian extension, which divides by two when
`Nat.card D` is odd (`half_add_half`). -/
noncomputable def half : Cx (GrLie D) →+ Cx (GrLie D) :=
  nsmulAddMonoidHom ((Nat.card D + 1) / 2)

/-- If `Nat.card D` is odd, `half D` divides by two. -/
theorem half_add_half (hodd : Odd (Nat.card D)) (u : Cx (GrLie D)) :
    half D u + half D u = u := by
  change ((Nat.card D + 1) / 2) • u + ((Nat.card D + 1) / 2) • u = u
  rw [← add_nsmul]
  obtain ⟨k, hk⟩ := hodd
  rw [show (Nat.card D + 1) / 2 + (Nat.card D + 1) / 2 = Nat.card D + 1 by omega, succ_nsmul,
    card_nsmul_cx, zero_add]

/-- The embedding of the Lie ring in its Gaussian extension. -/
def ι (a : GrLie D) : Cx (GrLie D) := mk a 0

/-- The embedding of the Lie ring in its Gaussian extension preserves brackets. -/
theorem lie_ι (a b : GrLie D) : ⁅ι a, ι b⁆ = ι ⁅a, b⁆ :=
  ext (by simp [ι]) (by simp [ι])

private theorem br_ι (a : GrLie D) (l : List (GrLie D)) : br (ι a) (l.map ι) = ι (br a l) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change ⁅br (ι a) (l.map ι), ι z⁆ = ι ⁅br a l, z⁆
    rw [ih, lie_ι]

variable [Finite D]

/-- For a finite group `D`, the weight spaces of `grAut σ` in the Gaussian extension. -/
noncomputable abbrev Wt (σ : MulAut D) : ℤ → AddSubgroup (Cx (GrLie D)) := W (grAut σ)

/-- For a finite group `D`, the subgroup of the elements of degree one and weight `1` for `σ`. -/
noncomputable def V₁ (σ : MulAut D) : AddSubgroup (Cx (GrLie D)) := Wt σ 1 ⊓ cxDeg1

/-- For a finite group `D`, the subgroup of the elements of degree one and weight `-1` for `σ`. -/
noncomputable def V₃ (σ : MulAut D) : AddSubgroup (Cx (GrLie D)) := Wt σ (-1) ⊓ cxDeg1

/-- For a finite group `D`, the action of an automorphism of `D` preserves the elements of degree
one. -/
theorem ext'_mem_cxDeg1 (σ : MulAut D) {u : Cx (GrLie D)} (hu : u ∈ (cxDeg1 : AddSubgroup _)) :
    ext' (grAut σ) u ∈ (cxDeg1 : AddSubgroup (Cx (GrLie D))) := by
  obtain ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩ := hu
  refine ⟨⟨σ y, ?_⟩, ⟨σ y', ?_⟩⟩
  · rw [re_ext', ← hy, grAut_sym1]
  · rw [im_ext', ← hy', grAut_sym1]

omit [Finite D] in
/-- Multiplication by `i` preserves the elements of degree one. -/
theorem J_mem_cxDeg1 {u : Cx (GrLie D)} (hu : u ∈ (cxDeg1 : AddSubgroup _)) :
    J u ∈ (cxDeg1 : AddSubgroup (Cx (GrLie D))) :=
  ⟨by rw [re_J]; exact neg_mem hu.2, by rw [im_J]; exact hu.1⟩

omit [Finite D] in
private theorem half_mem_cxDeg1 {u : Cx (GrLie D)} (hu : u ∈ (cxDeg1 : AddSubgroup _)) :
    half D u ∈ (cxDeg1 : AddSubgroup (Cx (GrLie D))) := by
  change ((Nat.card D + 1) / 2) • u ∈ cxDeg1
  exact nsmul_mem hu _

section Sigma

variable (σ : MulAut D) (hσ2 : ∀ y, σ (σ y) * y ∈ wt D 2)
include hσ2

/-- For a finite group `D`, if `σ²` inverts `D / [D, D]`, the square of `grAut σ` changes the sign
of the symbols of degree one. -/
theorem grAut_sq_sym1 (y : D) : grAut σ (grAut σ (sym1 y)) = -sym1 y := by
  rw [grAut_sym1, grAut_sym1]
  refine eq_neg_of_add_eq_zero_left ?_
  change sym 1 (σ (σ y)) (mem_wt_one _) + sym 1 y (mem_wt_one _) = 0
  rw [← sym_mul]
  exact sym_eq_zero _ (hσ2 y)

/-- For a finite group `D`, if `σ²` inverts `D / [D, D]`, the square of the action of `σ` changes
the sign of the elements of degree one of the Gaussian extension. -/
private theorem ext'_sq_cxDeg1 {u : Cx (GrLie D)} (hu : u ∈ (cxDeg1 : AddSubgroup (Cx (GrLie D)))) :
    ext' (grAut σ) (ext' (grAut σ) u) = -u := by
  obtain ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩ := hu
  refine ext ?_ ?_
  · rw [re_ext', re_ext', ← hy, grAut_sq_sym1 σ hσ2, re_neg, hy]
  · rw [im_ext', im_ext', ← hy', grAut_sq_sym1 σ hσ2, im_neg, hy']

end Sigma

/-- **Splitting the elements of degree one.** If `D` is a finite group of odd order and `σ²` inverts
`D / [D, D]`, every element of degree one of the Gaussian extension is a sum of elements of `V₁ σ`
and `V₃ σ`. -/
theorem mem_V₁_sup_V₃ (hodd : Odd (Nat.card D)) (σ : MulAut D) (hσ2 : ∀ y, σ (σ y) * y ∈ wt D 2)
    {u : Cx (GrLie D)} (hu : u ∈ (cxDeg1 : AddSubgroup _)) : u ∈ V₁ σ ⊔ V₃ σ := by
  have hss := ext'_sq_cxDeg1 σ hσ2 hu
  obtain ⟨h1, h3, he⟩ := mem_W_one_add (half D) (half_add_half hodd)
    (fun v => (map_nsmul (ext' (grAut σ)) ((Nat.card D + 1) / 2) v).symm)
    (fun v => (map_nsmul J ((Nat.card D + 1) / 2) v).symm) hss
  rw [← he]
  refine add_mem (AddSubgroup.mem_sup_left ⟨h1, half_mem_cxDeg1 (sub_mem hu
    (J_mem_cxDeg1 (ext'_mem_cxDeg1 σ hu)))⟩) (AddSubgroup.mem_sup_right ⟨h3, half_mem_cxDeg1
    (add_mem hu (J_mem_cxDeg1 (ext'_mem_cxDeg1 σ hu)))⟩)

/-- For a finite group `D` of class at most `c`, the weight spaces of `σ` and the subgroups `V₁ σ`
and `V₃ σ` satisfy `Setting` with `M = |C_D(σ)| ^ (2 * (c + 2))` and `N = c + 1`. -/
theorem setting (σ : MulAut D) {c : ℕ} (hc : (⊤ : Subgroup D).lowerCentralSeries c = ⊥) :
    Setting (Wt σ) (V₁ σ) (V₃ σ) (Nat.card {x : D // σ x = x} ^ (2 * (c + 2))) (c + 1) := by
  have : Finite (GrLie D) := finite_grLie hc
  refine ⟨fun k => W_four _ k, fun i j a ha b hb => lie_mem_W (grAut_lie σ) ha hb, ?_,
    inf_le_left, inf_le_left, fun u l hl hn => cx_br_eq_zero hc u l (fun z hz => ?_) hn⟩
  · let C := {a : GrLie D // grAut σ a = a}
    have hinj : Function.Injective fun u : Wt σ 0 => ((⟨re (u : Cx (GrLie D)),
        (mem_W_zero.mp u.2).1⟩ : C), (⟨im (u : Cx (GrLie D)), (mem_W_zero.mp u.2).2⟩ : C)) :=
      fun u v h => Subtype.ext (ext (congrArg (fun p : C × C => p.1.1) h)
        (congrArg (fun p : C × C => p.2.1) h))
    refine (Nat.card_le_card_of_injective _ hinj).trans ?_
    rw [Nat.card_prod, pow_mul', sq]
    exact Nat.mul_le_mul (card_fixed_grLie_le σ hc) (card_fixed_grLie_le σ hc)
  · rcases hl z hz with h | h
    exacts [h.2, h.2]

/-- **The class from stability.** Let `D` be a finite group of odd order and class at most `c`,
with `σ²` inverting `D / [D,D]`. Let `r ≥ 49` and suppose every element of `Jc` is killed by any
`r` letters from the union of the degree-one weight spaces `V₁ σ` and `V₃ σ`. If these spaces
satisfy `Stable` and, modulo `Jc`, `StableFour` at the respective indices specified below, then
`D` has class at most `4 * r + 12`. -/
private theorem lowerCentralSeries_eq_bot_of_stable (hodd : Odd (Nat.card D)) (σ : MulAut D)
    (hσ2 : ∀ y, σ (σ y) * y ∈ wt D 2) {c : ℕ} (hc : (⊤ : Subgroup D).lowerCentralSeries c = ⊥)
    {r : ℕ} (hr : 49 ≤ r) {Jc : AddSubgroup (Cx (GrLie D))}
    (hJ : ∀ u ∈ Jc, Killed {z | z ∈ V₁ σ ∨ z ∈ V₃ σ} r u)
    (hg : Stable (V₁ σ) (V₃ σ) (genIndex (Nat.card {x : D // σ x = x} ^ (2 * (c + 2))) (c + 1)
      (98 + 6 * Nat.card {x : D // σ x = x} ^ (2 * (c + 2)))))
    (hg4 : StableFour (V₁ σ) (V₃ σ) Jc
      (genIndex (Nat.card {x : D // σ x = x} ^ (2 * (c + 2))) (c + 1) (2 * (4 * r + 9)))) :
    (⊤ : Subgroup D).lowerCentralSeries (4 * r + 12) = ⊥ := by
  have : Finite (GrLie D) := finite_grLie hc
  have : Finite (Cx (GrLie D)) := inferInstanceAs (Finite (GrLie D × GrLie D))
  have : Group.IsNilpotent D := nilpotent_iff_lowerCentralSeries.mpr ⟨c, hc⟩
  refine lowerCentralSeries_eq_bot_of_br _ fun y l hl => ?_
  have h1 := br_eq_zero_of_sup (V₁ σ) (V₃ σ) (4 * r + 12)
    (fun v hv l hl' hlen => br_eq_zero (setting σ hc) hr hJ hg hg4 hv l hl' hlen)
    (mem_V₁_sup_V₃ hodd σ hσ2 (u := ι (sym1 y)) ⟨⟨y, rfl⟩, zero_mem _⟩) ((l.map sym1).map ι)
    (by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw
      exact mem_V₁_sup_V₃ hodd σ hσ2 ⟨⟨x, rfl⟩, zero_mem _⟩) (by simp [hl])
  rw [br_ι] at h1
  exact congrArg re h1

section Truncation

open Automorphisms

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
/-- An automorphism of a group maps each term of the lower central series into itself, by Mathlib's
`Subgroup.lowerCentralSeries_characteristic`. -/
theorem lcs_stable (σ : MulAut G) (n : ℕ) :
    ∀ x ∈ (⊤ : Subgroup G).lowerCentralSeries n, σ x ∈ (⊤ : Subgroup G).lowerCentralSeries n :=
  fun _ hx => characteristic_iff_le_comap.mp (lowerCentralSeries_characteristic ⊤ n) σ hx

/-- For a finite group `G`, the automorphism induced by `σ` on the quotient of `G` by the term `n`
of the lower central series, numbered from zero. -/
noncomputable def barAut (σ : MulAut G) (n : ℕ) :
    MulAut (G ⧸ (⊤ : Subgroup G).lowerCentralSeries n) :=
  quotientAut σ _ (lcs_stable σ n)

omit [Finite G] in
/-- The terms of the lower central series of the quotient of `G` by one of its terms are the images
of those of `G`, by Mathlib's `Subgroup.map_lowerCentralSeries`. -/
theorem lcs_quotient (n k : ℕ) :
    (⊤ : Subgroup (G ⧸ (⊤ : Subgroup G).lowerCentralSeries n)).lowerCentralSeries k =
      ((⊤ : Subgroup G).lowerCentralSeries k).map (QuotientGroup.mk' _) := by
  rw [map_lowerCentralSeries, map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]

omit [Finite G] in
/-- If `γ_{k+1} ≤ γ_{k+2}` in a nilpotent group, then `γ_{k+1} = 1`. -/
private theorem lcs_eq_bot_of_le [hG : Group.IsNilpotent G] {k : ℕ}
    (h : (⊤ : Subgroup G).lowerCentralSeries k ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) :
    (⊤ : Subgroup G).lowerCentralSeries k = ⊥ := by
  have hstep : ∀ j, (⊤ : Subgroup G).lowerCentralSeries k ≤
      (⊤ : Subgroup G).lowerCentralSeries (k + j) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      refine h.trans ?_
      rw [show k + (j + 1) = k + j + 1 by omega, lowerCentralSeries_succ, lowerCentralSeries_succ]
      exact commutator_mono ih le_rfl
  obtain ⟨c, hc⟩ := nilpotent_iff_lowerCentralSeries.mp hG
  rw [eq_bot_iff]
  refine (hstep c).trans ?_
  rw [← hc]
  exact lowerCentralSeries_antitone ⊤ (by omega)

/-- **The class from stability.** Let `G` be a finite nilpotent group of odd order, with `σ²`
inverting `G / [G,G]`. Let `r ≥ 49`. In the Gaussian extension for `G / γ_{4r+14}(G)`, suppose
every element of `Jc` is killed by any `r` letters from the union of the degree-one weight spaces
of weights `±1`. If these spaces satisfy `Stable` and, modulo `Jc`, `StableFour` at the respective
indices specified below, then `G` has class at most `4 * r + 12`. -/
theorem lowerCentralSeries_eq_bot_of_stable' [Group.IsNilpotent G] (hodd : Odd (Nat.card G))
    (σ : MulAut G) (hσ2 : ∀ y, σ (σ y) * y ∈ wt G 2) {r : ℕ} (hr : 49 ≤ r)
    {Jc : AddSubgroup (Cx (GrLie (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (4 * r + 13))))}
    (hJ : ∀ u ∈ Jc,
      Killed {z | z ∈ V₁ (barAut σ (4 * r + 13)) ∨ z ∈ V₃ (barAut σ (4 * r + 13))} r u)
    (hg : Stable (V₁ (barAut σ (4 * r + 13))) (V₃ (barAut σ (4 * r + 13)))
      (genIndex (Nat.card {x // barAut σ (4 * r + 13) x = x} ^ (2 * (4 * r + 13 + 2)))
        (4 * r + 13 + 1)
        (98 + 6 * Nat.card {x // barAut σ (4 * r + 13) x = x} ^ (2 * (4 * r + 13 + 2)))))
    (hg4 : StableFour (V₁ (barAut σ (4 * r + 13))) (V₃ (barAut σ (4 * r + 13))) Jc
      (genIndex (Nat.card {x // barAut σ (4 * r + 13) x = x} ^ (2 * (4 * r + 13 + 2)))
        (4 * r + 13 + 1) (2 * (4 * r + 9)))) :
    (⊤ : Subgroup G).lowerCentralSeries (4 * r + 12) = ⊥ := by
  set N := (⊤ : Subgroup G).lowerCentralSeries (4 * r + 13)
  have hc : (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries (4 * r + 13) = ⊥ := by
    rw [lcs_quotient, eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact (QuotientGroup.eq_one_iff x).mpr hx
  have hodd' : Odd (Nat.card (G ⧸ N)) :=
    Odd.of_dvd_nat hodd (Subgroup.card_quotient_dvd_card N)
  have hσ2' : ∀ y : G ⧸ N, barAut σ (4 * r + 13) (barAut σ (4 * r + 13) y) * y ∈ wt (G ⧸ N) 2 := by
    intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    have h1 : wt (G ⧸ N) 2 = (wt G 2).map (QuotientGroup.mk' N) := by
      unfold wt
      exact lcs_quotient _ _
    rw [h1]
    exact ⟨_, hσ2 y, by rw [QuotientGroup.mk'_apply, QuotientGroup.mk_mul]; rfl⟩
  have h2 := lowerCentralSeries_eq_bot_of_stable hodd' (barAut σ (4 * r + 13)) hσ2' hc hr hJ hg hg4
  rw [lcs_quotient, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h2
  exact lcs_eq_bot_of_le h2

end Truncation

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.LieBridge
