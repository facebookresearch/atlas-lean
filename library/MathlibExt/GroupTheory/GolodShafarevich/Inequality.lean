/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib

/-!
# The Golod–Shafarevich inequality for a filtered algebra
-/

@[expose] public section

open NumberField Module Finset
open scoped Pointwise ComplexConjugate

namespace GolodShafarevich.Internal

/- The recurrence behind the Golod–Shafarevich inequality. A bounded sequence of natural
numbers with `b 0 = 0`, `b 1 = 1` and `b (m + 2) + r b m ≥ 1 + d b (m + 1)` for all `m`, with
`d ≥ 1`, forces `d ^ 2 < 4 r`. -/
theorem sq_lt_four_mul_of_recurrence (b : ℕ → ℕ) {d r D : ℕ} (hd : 1 ≤ d) (h0 : b 0 = 0)
    (h1 : b 1 = 1) (hD : ∀ m, b m ≤ D) (hrec : ∀ m, 1 + d * b (m + 1) ≤ b (m + 2) + r * b m) :
    d ^ 2 < 4 * r := by
  by_contra hcon
  push Not at hcon
  have hdisc : (0 : ℝ) ≤ (d : ℝ) ^ 2 / 4 - r := by
    have : ((4 * r : ℕ) : ℝ) ≤ ((d ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcon
    push_cast at this
    linarith
  set σ := Real.sqrt ((d : ℝ) ^ 2 / 4 - r) with hσ
  have hσ2 : σ ^ 2 = (d : ℝ) ^ 2 / 4 - r := Real.sq_sqrt hdisc
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hσd : σ ≤ (d : ℝ) / 2 := by
    rw [hσ, Real.sqrt_le_left (by positivity)]
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  set lam := (d : ℝ) / 2 + σ with hlam
  set mu := (d : ℝ) / 2 - σ with hmu
  have hlam1 : 1 ≤ lam := by
    rcases Nat.lt_or_ge d 2 with h | h
    · have hd1 : d = 1 := by omega
      have hr0 : r = 0 := by subst hd1; omega
      have : σ = 1 / 2 := by
        rw [hσ, hd1, hr0]
        norm_num
      rw [hlam, this, hd1]
      norm_num
    · have : (2 : ℝ) ≤ d := by exact_mod_cast h
      linarith
  have hmu0 : 0 ≤ mu := by linarith
  have hsum : lam + mu = d := by ring
  have hprod : lam * mu = r := by
    have : lam * mu = (d : ℝ) ^ 2 / 4 - σ ^ 2 := by ring
    rw [this, hσ2]
    ring
  set e : ℕ → ℝ := fun m => (b (m + 1) : ℝ) - mu * b m with he
  have hstep : ∀ m, lam * e m + 1 ≤ e (m + 1) := by
    intro m
    have h := hrec m
    have h' : (1 : ℝ) + d * b (m + 1) ≤ b (m + 2) + r * b m := by exact_mod_cast h
    simp only [he]
    rw [← hsum, ← hprod] at h'
    nlinarith
  have hgrow : ∀ m : ℕ, (m : ℝ) + 1 ≤ e m := by
    intro m
    induction m with
    | zero => simp [he, h0, h1]
    | succ m ih =>
      have := hstep m
      push_cast
      nlinarith
  have hbound : e D ≤ D := by
    simp only [he]
    have h2 : (b (D + 1) : ℝ) ≤ D := by exact_mod_cast hD (D + 1)
    have h3 : 0 ≤ mu * b D := mul_nonneg hmu0 (Nat.cast_nonneg _)
    linarith
  have := hgrow D
  linarith

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]

/- The filtration `J 0 = A`, `J (n + 1) = J n * I` of an algebra by powers of a subspace. -/
def gsFilt (I : Submodule F A) : ℕ → Submodule F A
  | 0 => ⊤
  | n + 1 => gsFilt I n * I

omit [FiniteDimensional F A] in
private theorem mem_gsFilt_mul_right (I : Submodule F A) (hIright : ∀ (a : A) {z : A}, z ∈ I →
    z * a ∈ I)
    (a : A) : ∀ (n : ℕ) {z : A}, z ∈ gsFilt I n → z * a ∈ gsFilt I n
  | 0, _, _ => Submodule.mem_top
  | n + 1, z, hz => by
    simp only [gsFilt] at hz ⊢
    refine Submodule.mul_induction_on hz (fun u hu w hw => ?_) (fun z₁ z₂ h₁ h₂ => ?_)
    · rw [mul_assoc]
      exact Submodule.mul_mem_mul hu (hIright a hw)
    · rw [add_mul]
      exact add_mem h₁ h₂

/- The submodule of tuples with all entries in `S`, as a product. -/
private def piSubEquiv (ι : Type*) (S : Submodule F A) :
    (Submodule.pi Set.univ (fun _ : ι => S)) ≃ₗ[F] (ι → S) where
  toFun v i := ⟨v.1 i, v.2 i (Set.mem_univ i)⟩
  invFun w := ⟨fun i => (w i : A), fun i _ => (w i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finrank_pi_sub (ι : Type*) [Fintype ι] (S : Submodule F A) :
    finrank F (Submodule.pi Set.univ (fun _ : ι => S)) = Fintype.card ι * finrank F S := by
  rw [(piSubEquiv ι S).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

private theorem finrank_fun (ι : Type*) [Fintype ι] :
    finrank F (ι → A) = Fintype.card ι * finrank F A := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem finrank_range_add_le {V W : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] (g : V →ₗ[F] W) (U : Submodule F V) :
    finrank F (LinearMap.range g) + finrank F U ≤ finrank F (U.map g) + finrank F V := by
  obtain ⟨C, hC⟩ := U.exists_isCompl
  have h1 : LinearMap.range g = U.map g ⊔ C.map g := by
    rw [← Submodule.map_sup, hC.sup_eq_top, Submodule.map_top]
  have h2 := Submodule.finrank_add_eq_of_isCompl hC
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (U.map g) (C.map g)
  have h4 := Submodule.finrank_map_le g C
  rw [h1]
  omega

private theorem finrank_map_add_finrank_ker {V W : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (p : Submodule F V)
    (hp : LinearMap.ker f ≤ p) :
    finrank F (p.map f) + finrank F (LinearMap.ker f) = finrank F p := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict p)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, (Submodule.comapSubtypeEquivOfLe hp).finrank_eq]

/- The Golod–Shafarevich inequality (presentation form). Let `A` be a finite-dimensional
algebra over a field `F` and `I` a two-sided ideal of codimension one. Suppose `x₁, …, x_d ∈ I`
generate `I` as a left ideal, and that every relation `∑ vᵢ xᵢ = 0` is a left combination of
`r` relation vectors `y₁, …, y_r` whose entries all lie in `I`. If `d ≥ 1`, then `d² < 4 r`. -/
theorem golodShafarevich_inequality (I : Submodule F A)
    (hIleft : ∀ (a : A) {z : A}, z ∈ I → a * z ∈ I)
    (hIright : ∀ (a : A) {z : A}, z ∈ I → z * a ∈ I) (hcodim : finrank F I + 1 = finrank F A)
    {d r : ℕ} (x : Fin d → A) (hx : ∀ i, x i ∈ I)
    (hxI : ∀ z ∈ I, ∃ c : Fin d → A, ∑ i, c i * x i = z)
    (y : Fin r → Fin d → A) (hy : ∀ j i, y j i ∈ I)
    (hexact : ∀ v : Fin d → A, ∑ i, v i * x i = 0 → ∃ w : Fin r → A, ∀ i, v i = ∑ j, w j * y j i)
    (hd : 1 ≤ d) : d ^ 2 < 4 * r := by
  classical
  set D := finrank F A with hD
  set J := gsFilt I with hJ
  -- the two maps
  set f : (Fin d → A) →ₗ[F] A := ∑ i, (LinearMap.mulRight F (x i)).comp (LinearMap.proj i) with hf
  set g : (Fin r → A) →ₗ[F] (Fin d → A) :=
    LinearMap.pi fun i => ∑ j, (LinearMap.mulRight F (y j i)).comp (LinearMap.proj j) with hg
  have hf_apply : ∀ v, f v = ∑ i, v i * x i := by
    intro v
    simp [hf]
  have hg_apply : ∀ w i, g w i = ∑ j, w j * y j i := by
    intro w i
    simp [hg]
  set V : ℕ → Submodule F (Fin d → A) := fun n => Submodule.pi Set.univ (fun _ => J n) with hV
  set U : ℕ → Submodule F (Fin r → A) := fun n => Submodule.pi Set.univ (fun _ => J n) with hU
  -- `f` maps `J n ^ d` onto `J (n + 1)`
  have hmapV : ∀ n, (V n).map f = J (n + 1) := by
    intro n
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      rw [hf_apply]
      exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul (hv i (Set.mem_univ i)) (hx i)
    · intro z hz
      simp only [hJ, gsFilt] at hz
      refine Submodule.mul_induction_on hz (fun u hu w hw => ?_) (fun z₁ z₂ h₁ h₂ => ?_)
      · obtain ⟨c, hc⟩ := hxI w hw
        refine ⟨fun i => u * c i, fun i _ => mem_gsFilt_mul_right I hIright (c i) n hu, ?_⟩
        rw [hf_apply, ← hc, Finset.mul_sum]
        simp only [mul_assoc]
      · exact add_mem h₁ h₂
  -- `g` maps `J n ^ r` into `J (n + 1) ^ d`
  have hmapU : ∀ n, (U n).map g ≤ V (n + 1) := by
    rintro n _ ⟨w, hw, rfl⟩ i -
    rw [hg_apply]
    exact Submodule.sum_mem _ fun j _ => Submodule.mul_mem_mul (hw j (Set.mem_univ j)) (hy j i)
  have hJ1 : J 1 = I := by
    apply le_antisymm
    · intro z hz
      simp only [hJ, gsFilt] at hz
      refine Submodule.mul_induction_on hz (fun u _ w hw => hIleft u hw) (fun _ _ h₁ h₂ => ?_)
      exact add_mem h₁ h₂
    · intro z hz
      simp only [hJ, gsFilt]
      simpa using Submodule.mul_mem_mul (Submodule.mem_top (x := (1 : A))) hz
  have hV0 : V 0 = ⊤ := by
    ext v
    simp [hV, hJ, gsFilt]
  have hrange : LinearMap.range f = J 1 := by
    rw [← hmapV 0, hV0, Submodule.map_top]
  have hker_le : LinearMap.ker f ≤ LinearMap.range g := by
    intro v hv
    rw [LinearMap.mem_ker, hf_apply] at hv
    obtain ⟨w, hw⟩ := hexact v hv
    exact ⟨w, funext fun i => by rw [hg_apply, hw i]⟩
  -- dimensions
  have hfinV : ∀ n, finrank F (V n) = d * finrank F (J n) := by
    intro n
    rw [hV, finrank_pi_sub, Fintype.card_fin]
  have hfinU : ∀ n, finrank F (U n) = r * finrank F (J n) := by
    intro n
    rw [hU, finrank_pi_sub, Fintype.card_fin]
  have hfund : finrank F (Fin d → A) = d * D := by rw [finrank_fun, Fintype.card_fin]
  have hfunr : finrank F (Fin r → A) = r * D := by rw [finrank_fun, Fintype.card_fin]
  have hker : finrank F (LinearMap.ker f) + finrank F (J 1) = d * D := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hfund] at this
    omega
  have hstep : ∀ n, finrank F (LinearMap.ker f) + finrank F (J (n + 2)) + r * finrank F (J n) ≤
      d * finrank F (J (n + 1)) + r * D := by
    intro n
    set P := V (n + 1) ⊔ LinearMap.range g with hP
    have h1 : LinearMap.ker f ≤ P := hker_le.trans le_sup_right
    have h2 : J (n + 2) ≤ P.map f := by
      rw [← hmapV (n + 1)]
      exact Submodule.map_mono le_sup_left
    have h3 := finrank_map_add_finrank_ker f P h1
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq (V (n + 1)) (LinearMap.range g)
    have h5 : finrank F ↥((U n).map g) ≤ finrank F ↥(V (n + 1) ⊓ LinearMap.range g) :=
      Submodule.finrank_mono (le_inf (hmapU n) LinearMap.map_le_range)
    have h6 := finrank_range_add_le g (U n)
    have h7 := Submodule.finrank_mono h2
    rw [hfinV, hfinU, hfunr] at *
    nlinarith
  -- the recurrence
  have hJle : ∀ n, finrank F (J n) ≤ D := fun n => Submodule.finrank_le _
  set b : ℕ → ℕ := fun n => D - finrank F (J n) with hb
  have hJ0 : finrank F (J 0) = D := by
    rw [hJ, hD]
    exact finrank_top F A
  refine sq_lt_four_mul_of_recurrence b hd ?_ ?_ (fun m => Nat.sub_le _ _) ?_
  · simp [hb, hJ0]
  · simp only [hb]
    rw [hJ1]
    omega
  · intro m
    have h1 := hstep m
    have h2 := hJle m
    have h3 := hJle (m + 1)
    have h4 := hJle (m + 2)
    have hJ1' : finrank F (J 1) + 1 = D := by rw [hJ1]; exact hcodim
    simp only [hb]
    zify [h2, h3, h4]
    have h1' : (finrank F (LinearMap.ker f) : ℤ) + finrank F (J (m + 2)) +
        r * finrank F (J m) ≤ d * finrank F (J (m + 1)) + r * D := by exact_mod_cast h1
    have hker' : (finrank F (LinearMap.ker f) : ℤ) + finrank F (J 1) = d * D := by
      exact_mod_cast hker
    have hJ1'' : (finrank F (J 1) : ℤ) + 1 = D := by exact_mod_cast hJ1'
    nlinarith

end GolodShafarevich.Internal
