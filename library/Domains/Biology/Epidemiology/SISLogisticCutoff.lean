/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
public import MathlibExt.Probability.MarkovMixing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Cutoff for the logistic SIS epidemic with self-infection

In a population of size `N`, the number of infected individuals is the continuous-time Markov
chain on `{0, …, N}` with jumps `x → x + 1` at rate `λ x (N - x) / N + ε (N - x)` and
`x → x - 1` at rate `μ x`, where `λ, μ, ε > 0`. It is studied through its transition
semigroup `ProbabilityTheory.ctmcTransition`, and total variation is
`MathlibExt.Probability.MarkovMixing.tvDist`.

## Main result

* `cutoff`: **He, Luczak and Ross (2025), Theorem 1.2.** The chains have stationary laws `π_N`
  and exhibit cutoff at `t_N = (1/2J) log N`, `J = √((λ-μ-ε)² + 4λε)`, with a window of
  constant size.

## Proof outline

Write `x⋆` for the equilibrium of the fluid limit and `κ = J - λ x⋆`. The coordinate
`G(x) = (N x⋆ - x) / (N κ + λ x)` linearizes the fluid limit, and the generator satisfies
`-J G ≤ Q G ≤ -J G + K₁ / N` and `Q G² ≤ -2 J G² + K₂ / N`. A Grönwall argument for the
semigroup then bounds the first two moments of `G`.

* Lower bound: for fixed shift `s` and sufficiently large `N`, starting from `0`,
  the mean of `G` at `t_N - s` is at least
  `e^{J s} x⋆ / (κ √N)`, while `G` has variance `O(1 / N)` both at that time and under `π_N`.
  Testing against the indicator of `{G ≥ e^{J s} x⋆ / (2 κ √N)}` gives
  `ρ_N(t_N - s) ≥ 1 - L e^{-2 J s}`.
* Upper bound: two copies of the chain are run under the coalescing coupling, which moves them
  independently until they meet. Its marginals are the original semigroup, so total variation
  is at most the probability that the copies have not met. For fixed time shifts and
  sufficiently large `N`, each copy at `t_N` is within `O(1 / √N)` of the equilibrium
  value zero in the coordinate `G` in root mean square. Using the square-root Lyapunov
  function `√|G(X) - G(Y)|` gives an upper bound of order `r^{-1/4}` on the limiting
  upper total variation distance at `t_N + r` as `r` grows.

The stationary law is built explicitly from detailed balance.

## References

* R. He, M. Luczak and N. Ross, "Cutoff for the logistic SIS epidemic model with
  self-infection", Adv. Appl. Probab. 57 (2025), 1456–1483,
  https://doi.org/10.1017/apr.2025.16 (arXiv:2407.18446), Theorem 1.2.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SISLogisticCutoffWanted

open ProbabilityTheory Filter Topology Matrix MathlibExt.Probability.MarkovMixing

/-- The rate matrix of the SIS logistic chain with self-infection on the states `0, …, N`:
from `x` the chain jumps to `x + 1` at rate `λ x (N - x) / N + ε (N - x)` and to `x - 1`
at rate `μ x`; the diagonal entry is minus the total rate. It is a rate matrix
(`IsRateMatrix`) whenever `λ, μ, ε ≥ 0`. -/
noncomputable def sisRateMatrix (N : ℕ) (lam mu eps : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j =>
    if (j : ℕ) = (i : ℕ) + 1 then
      lam * (i : ℝ) * ((N : ℝ) - (i : ℝ)) / (N : ℝ) + eps * ((N : ℝ) - (i : ℝ))
    else if (j : ℕ) + 1 = (i : ℕ) then mu * (i : ℝ)
    else if j = i then
      -(lam * (i : ℝ) * ((N : ℝ) - (i : ℝ)) / (N : ℝ) + eps * ((N : ℝ) - (i : ℝ))
        + mu * (i : ℝ))
    else 0

/-- The constant `J = √((λ-μ-ε)² + 4λε)` setting the cutoff time (He, Luczak and Ross,
Theorem 1.2). -/
noncomputable def cutoffJ (lam mu eps : ℝ) : ℝ :=
  Real.sqrt ((lam - mu - eps) ^ 2 + 4 * lam * eps)

/-- The cutoff time `t_N = (1/2J) log N` (He, Luczak and Ross, Theorem 1.2). -/
noncomputable def cutoffTime (N : ℕ) (lam mu eps : ℝ) : ℝ :=
  (1 / (2 * cutoffJ lam mu eps)) * Real.log N

/-- The worst-case total variation distance `ρ_N(t) = max_x ‖P^t_N(x, ·) - π‖_TV` from the
transition semigroup at time `t` to `π`, over all initial states `x`. -/
noncomputable def worstTV (N : ℕ) (lam mu eps t : ℝ) (π : Fin (N + 1) → ℝ) : ℝ :=
  ⨆ (x : Fin (N + 1)), tvDist (fun y => ctmcTransition (sisRateMatrix N lam mu eps) t x y) π

open Finset

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem hasDerivAt_entry (Q : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s => ctmcTransition Q s i j) ((ctmcTransition Q t * Q) i j) t := by
  have h := hasDerivAt_ctmcTransition_forward Q t
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) j

private theorem hasDerivAt_entry' (Q : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s => ctmcTransition Q s i j) ((Q * ctmcTransition Q t) i j) t := by
  have h := hasDerivAt_ctmcTransition_backward Q t
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) j

private theorem hasDerivAt_mulVec (Q : Matrix ι ι ℝ) (V : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => (ctmcTransition Q s *ᵥ V) i)
      ((ctmcTransition Q t *ᵥ (Q *ᵥ V)) i) t := by
  have h : HasDerivAt (fun s => ∑ j, ctmcTransition Q s i j * V j)
      (∑ j, (ctmcTransition Q t * Q) i j * V j) t :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_entry Q t i j).mul_const (V j)
  rw [Matrix.mulVec_mulVec]
  simpa only [mulVec, dotProduct] using h

private theorem mulVec_le_mulVec {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {t : ℝ} (ht : 0 ≤ t)
    {V W : ι → ℝ} (h : ∀ j, V j ≤ W j) (i : ι) :
    (ctmcTransition Q t *ᵥ V) i ≤ (ctmcTransition Q t *ᵥ W) i := by
  simp only [mulVec, dotProduct]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hQ.ctmcTransition_nonneg ht i j)

private theorem mulVec_const {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) (t c : ℝ) (i : ι) :
    (ctmcTransition Q t *ᵥ fun _ => c) i = c := by
  simp only [mulVec, dotProduct, ← sum_mul, hQ.sum_ctmcTransition t i, one_mul]

private theorem mulVec_nonneg {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {t : ℝ} (ht : 0 ≤ t)
    {V : ι → ℝ} (h : ∀ j, 0 ≤ V j) (i : ι) : 0 ≤ (ctmcTransition Q t *ᵥ V) i := by
  simpa [mulVec_const hQ] using mulVec_le_mulVec hQ ht (V := fun _ => (0 : ℝ)) h i

/-- Grönwall bound for the transition semigroup: for `c > 0`, `K ≥ 0` and `t ≥ 0`,
the drift condition `Q V ≤ -c V + K` gives `P_t V ≤ e^{-c t} V + K / c`. -/
private theorem mulVec_le_of_generator_le {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {V : ι → ℝ}
    {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hV : ∀ j, (Q *ᵥ V) j ≤ -c * V j + K) {t : ℝ}
    (ht : 0 ≤ t) (i : ι) :
    (ctmcTransition Q t *ᵥ V) i ≤ Real.exp (-c * t) * V i + K / c := by
  set L := K / c with hLdef
  have hL : c * L = K := by rw [hLdef]; field_simp
  set u : ℝ → ℝ := fun s => (ctmcTransition Q s *ᵥ V) i with hu_def
  have hu : ∀ s, HasDerivAt u ((ctmcTransition Q s *ᵥ (Q *ᵥ V)) i) s :=
    fun s => hasDerivAt_mulVec Q V s i
  set h : ℝ → ℝ := fun s => Real.exp (c * s) * (u s - L) with hh_def
  have hh : ∀ s, HasDerivAt h (Real.exp (c * s) * (c * u s - c * L +
      (ctmcTransition Q s *ᵥ (Q *ᵥ V)) i)) s := by
    intro s
    have h1 : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * s) * c) s := by
      simpa using ((hasDerivAt_id s).const_mul c).exp
    convert h1.mul ((hu s).sub_const L) using 1
    ring
  have hanti : AntitoneOn h (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun s _ => (hh s).continuousAt.continuousWithinAt
    · exact fun s _ => (hh s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hh s).deriv]
      have hle : (ctmcTransition Q s *ᵥ (Q *ᵥ V)) i ≤ -c * u s + K := by
        calc (ctmcTransition Q s *ᵥ (Q *ᵥ V)) i
            ≤ (ctmcTransition Q s *ᵥ (fun j => -c * V j + K)) i :=
              mulVec_le_mulVec hQ (le_of_lt hs) hV i
          _ = -c * u s + K := by
              have e : (fun j => -c * V j + K) = (-c) • V + fun _ => K := by
                ext j; simp
              rw [e, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, mulVec_const hQ,
                smul_eq_mul]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      linarith
  have h0 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  have hu0 : u 0 = V i := by simp [hu_def, ctmcTransition_zero]
  simp only [hh_def, mul_zero, Real.exp_zero, one_mul, hu0] at h0
  have he : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-c * t)
  have hL0 : 0 ≤ L := div_nonneg hK hc.le
  have key : u t - L ≤ Real.exp (-c * t) * (V i - L) := by
    have := mul_le_mul_of_nonneg_left h0 hpos.le
    rwa [← mul_assoc, he, one_mul] at this
  have : u t ≤ Real.exp (-c * t) * V i + L := by nlinarith
  exact this

/-- A linear-in-time bound from a pointwise generator bound `Q V ≤ W`. -/
private theorem mulVec_le_add_of_generator_le {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q)
    {V W : ι → ℝ} (hV : ∀ j, (Q *ᵥ V) j ≤ W j) {a b k : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (i : ι) (hk : ∀ s ∈ Set.Icc a b, (ctmcTransition Q s *ᵥ W) i ≤ k) :
    (ctmcTransition Q b *ᵥ V) i ≤ (ctmcTransition Q a *ᵥ V) i + k * (b - a) := by
  have hh : ∀ s, HasDerivAt (fun s => (ctmcTransition Q s *ᵥ V) i - k * s)
      ((ctmcTransition Q s *ᵥ (Q *ᵥ V)) i - k) s := by
    intro s
    have h2 : HasDerivAt (fun s : ℝ => k * s) k s := by
      simpa using (hasDerivAt_id s).const_mul k
    exact (hasDerivAt_mulVec Q V s i).sub h2
  have hanti : AntitoneOn (fun s => (ctmcTransition Q s *ᵥ V) i - k * s) (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun s _ => (hh s).continuousAt.continuousWithinAt
    · exact fun s _ => (hh s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hh s).deriv]
      have h1 := mulVec_le_mulVec hQ (ha.trans hs.1.le) hV i
      have h2 := hk s ⟨hs.1.le, hs.2.le⟩
      linarith
  have := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only at this
  linarith

/-- A stationary vector of the generator is stationary for the semigroup. -/
private theorem vecMul_ctmcTransition {Q : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : π ᵥ* Q = 0)
    (t : ℝ) : π ᵥ* ctmcTransition Q t = π := by
  ext z
  have hf : ∀ s, HasDerivAt (fun s => ∑ y, π y * ctmcTransition Q s y z) 0 s := by
    intro s
    have h : HasDerivAt (fun s => ∑ y, π y * ctmcTransition Q s y z)
        (∑ y, π y * (Q * ctmcTransition Q s) y z) s :=
      HasDerivAt.fun_sum fun y _ => (hasDerivAt_entry' Q s y z).const_mul (π y)
    have e : ∑ y, π y * (Q * ctmcTransition Q s) y z = 0 := by
      have : (π ᵥ* (Q * ctmcTransition Q s)) z = 0 := by
        rw [← Matrix.vecMul_vecMul, hπ, Matrix.zero_vecMul]; rfl
      simpa [vecMul, dotProduct] using this
    rwa [e] at h
  have := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
  simp only [ctmcTransition_zero] at this
  simpa [vecMul, dotProduct, Matrix.one_apply] using this

omit [DecidableEq ι] in
private theorem dotProduct_mulVec_eq_zero {Q : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : π ᵥ* Q = 0)
    (V : ι → ℝ) : ∑ x, π x * (Q *ᵥ V) x = 0 := by
  have := Matrix.dotProduct_mulVec π Q V
  rw [hπ, zero_dotProduct] at this
  simpa [dotProduct] using this

/-! ### The coalescing coupling -/

/-- The coalescing coupling of two copies of the chain with generator `Q`: off the diagonal
the two coordinates jump independently, on the diagonal they jump together. -/
private def coupling (Q : Matrix ι ι ℝ) : Matrix (ι × ι) (ι × ι) ℝ := fun p q =>
  if p.1 = p.2 then (if q.1 = q.2 then Q p.1 q.1 else 0)
  else (if q.2 = p.2 then Q p.1 q.1 else 0) + (if q.1 = p.1 then Q p.2 q.2 else 0)

private theorem isRateMatrix_coupling {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) :
    IsRateMatrix (coupling Q) where
  nonneg_of_ne := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hne
    simp only [coupling]
    by_cases hxy : x = y
    · rw [ite_eq_left hxy]
      split_ifs with h
      · exact hQ.nonneg_of_ne fun h' => hne (Prod.ext h' (hxy.symm.trans (h'.trans h)))
      · exact le_rfl
    · rw [ite_eq_right hxy]
      apply add_nonneg
      · split_ifs with h
        · exact hQ.nonneg_of_ne fun h' => hne (Prod.ext h' h.symm)
        · exact le_rfl
      · split_ifs with h
        · exact hQ.nonneg_of_ne fun h' => hne (Prod.ext h.symm h')
        · exact le_rfl
  sum_row := by
    rintro ⟨x, y⟩
    by_cases hxy : x = y
    · simp [coupling, hxy, Fintype.sum_prod_type, hQ.sum_row]
    · simp [coupling, hxy, Fintype.sum_prod_type, Finset.sum_add_distrib, hQ.sum_row]

/-- Lumpability passes to powers: if the fibres of `f` lump `A` into `B`, they lump `A ^ n`
into `B ^ n`. -/
private theorem sum_fiber_pow {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → ι)
    {A : Matrix κ κ ℝ} {B : Matrix ι ι ℝ}
    (h : ∀ p z, ∑ q ∈ univ.filter (fun q => f q = z), A p q = B (f p) z) (n : ℕ) (p : κ)
    (z : ι) : ∑ q ∈ univ.filter (fun q => f q = z), (A ^ n) p q = (B ^ n) (f p) z := by
  induction n generalizing z with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_filter]
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h]
    rw [← Finset.sum_fiberwise univ f]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl (g := fun r => (A ^ n) p r * B y z)
      (fun r hr => by rw [(Finset.mem_filter.1 hr).2]), ← Finset.sum_mul, ih]

/-- Lumpability passes to the transition semigroup. -/
private theorem sum_fiber_ctmcTransition {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → ι)
    {A : Matrix κ κ ℝ} {B : Matrix ι ι ℝ}
    (h : ∀ p z, ∑ q ∈ univ.filter (fun q => f q = z), A p q = B (f p) z) (t : ℝ) (p : κ)
    (z : ι) :
    ∑ q ∈ univ.filter (fun q => f q = z), ctmcTransition A t p q =
      ctmcTransition B t (f p) z := by
  let := Matrix.linftyOpNormedRing (n := κ) (α := ℝ)
  let := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := κ) (α := ℝ)
  let := Matrix.linftyOpNormedRing (n := ι) (α := ℝ)
  let := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := ι) (α := ℝ)
  have hA : ∀ q, HasSum (fun n => ((n.factorial : ℝ)⁻¹ • (t • A) ^ n) p q)
      (ctmcTransition A t p q) := fun q =>
    Pi.hasSum.mp (Pi.hasSum.mp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)) p) q
  have hB : HasSum (fun n => ((n.factorial : ℝ)⁻¹ • (t • B) ^ n) (f p) z)
      (ctmcTransition B t (f p) z) :=
    Pi.hasSum.mp (Pi.hasSum.mp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)) (f p)) z
  have ht : ∀ p z, ∑ q ∈ univ.filter (fun q => f q = z), (t • A) p q = (t • B) (f p) z := by
    intro p z
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, h]
  have hsum := hasSum_sum (s := univ.filter (fun q => f q = z)) fun q _ => hA q
  refine hsum.unique ?_
  convert hB using 1
  ext n
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_fiber_pow f ht n p z]

omit [DecidableEq ι] in
private theorem sum_filter_fst [DecidableEq ι] (F : ι × ι → ℝ) (z : ι) :
    ∑ q ∈ univ.filter (fun q : ι × ι => q.1 = z), F q = ∑ w, F (z, w) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single z]
  · simp
  · intro b _ hb; simp [hb]
  · simp

omit [DecidableEq ι] in
private theorem sum_filter_snd [DecidableEq ι] (F : ι × ι → ℝ) (z : ι) :
    ∑ q ∈ univ.filter (fun q : ι × ι => q.2 = z), F q = ∑ w, F (w, z) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp

private theorem coupling_fst {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) (p : ι × ι) (z : ι) :
    ∑ q ∈ univ.filter (fun q : ι × ι => q.1 = z), coupling Q p q = Q p.1 z := by
  obtain ⟨x, y⟩ := p
  rw [sum_filter_fst]
  by_cases hxy : x = y
  · subst hxy
    simp [coupling]
  · simp [coupling, hxy, Finset.sum_add_distrib, hQ.sum_row]

private theorem coupling_snd {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) (p : ι × ι) (z : ι) :
    ∑ q ∈ univ.filter (fun q : ι × ι => q.2 = z), coupling Q p q = Q p.2 z := by
  obtain ⟨x, y⟩ := p
  rw [sum_filter_snd]
  by_cases hxy : x = y
  · subst hxy
    simp [coupling]
  · simp [coupling, hxy, Finset.sum_add_distrib, hQ.sum_row]

/-- The first marginal of the coupled semigroup is the original semigroup. -/
private theorem coupling_mulVec_fst {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) (t : ℝ)
    (F : ι → ℝ) (p : ι × ι) :
    (ctmcTransition (coupling Q) t *ᵥ fun q => F q.1) p = (ctmcTransition Q t *ᵥ F) p.1 := by
  simp only [mulVec, dotProduct]
  rw [← Finset.sum_fiberwise univ Prod.fst]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_congr rfl (g := fun q => ctmcTransition (coupling Q) t p q * F z)
    (fun q hq => by rw [(Finset.mem_filter.1 hq).2]), ← Finset.sum_mul,
    sum_fiber_ctmcTransition Prod.fst (coupling_fst hQ) t p z]

/-- The second marginal of the coupled semigroup is the original semigroup. -/
private theorem coupling_mulVec_snd {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) (t : ℝ)
    (F : ι → ℝ) (p : ι × ι) :
    (ctmcTransition (coupling Q) t *ᵥ fun q => F q.2) p = (ctmcTransition Q t *ᵥ F) p.2 := by
  simp only [mulVec, dotProduct]
  rw [← Finset.sum_fiberwise univ Prod.snd]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_congr rfl (g := fun q => ctmcTransition (coupling Q) t p q * F z)
    (fun q hq => by rw [(Finset.mem_filter.1 hq).2]), ← Finset.sum_mul,
    sum_fiber_ctmcTransition Prod.snd (coupling_snd hQ) t p z]

/-- The indicator of the off-diagonal pairs. -/
private def offDiag (q : ι × ι) : ℝ := if q.1 = q.2 then 0 else 1

/-- The **coupling inequality**: total variation between two rows is at most the probability
that the coupled chains have not met. -/
private theorem tvDist_le_coupling {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {t : ℝ}
    (ht : 0 ≤ t) (x y : ι) :
    tvDist (fun z => ctmcTransition Q t x z)
        (fun z => ctmcTransition Q t y z) ≤
      (ctmcTransition (coupling Q) t *ᵥ offDiag) (x, y) := by
  set P := ctmcTransition (coupling Q) t with hP
  have hnn : ∀ q, 0 ≤ P (x, y) q := fun q =>
    (isRateMatrix_coupling hQ).ctmcTransition_nonneg ht _ q
  have h1 : ∀ z, ctmcTransition Q t x z = ∑ w, P (x, y) (z, w) := by
    intro z
    rw [← sum_fiber_ctmcTransition Prod.fst (coupling_fst hQ) t (x, y) z, sum_filter_fst]
  have h2 : ∀ z, ctmcTransition Q t y z = ∑ w, P (x, y) (w, z) := by
    intro z
    rw [← sum_fiber_ctmcTransition Prod.snd (coupling_snd hQ) t (x, y) z, sum_filter_snd]
  set g : ι → ι → ℝ := fun z w => if z = w then 0 else 1 with hg
  have hterm : ∀ z w, |P (x, y) (z, w) - P (x, y) (w, z)| ≤
      g z w * P (x, y) (z, w) + g w z * P (x, y) (w, z) := by
    intro z w
    by_cases hzw : z = w
    · subst hzw; simp [hg]
    · have := hnn (z, w); have := hnn (w, z)
      simp only [hg, hzw, Ne.symm hzw, ite_false, one_mul]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hS : ∑ z, ∑ w, g w z * P (x, y) (w, z) = ∑ z, ∑ w, g z w * P (x, y) (z, w) :=
    Finset.sum_comm
  have hR : (P *ᵥ offDiag) (x, y) = ∑ z, ∑ w, g z w * P (x, y) (z, w) := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, offDiag, hg]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  rw [hR, tvDist]
  simp only [h1, h2]
  calc 1 / 2 * ∑ z, |∑ w, P (x, y) (z, w) - ∑ w, P (x, y) (w, z)|
      ≤ 1 / 2 * ∑ z, ∑ w, (g z w * P (x, y) (z, w) + g w z * P (x, y) (w, z)) := by
        gcongr with z
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => hterm z w)
    _ = ∑ z, ∑ w, g z w * P (x, y) (z, w) := by
        simp only [Finset.sum_add_distrib, hS]; ring

/-- The coupled generator off the diagonal: the coordinates move independently. -/
private theorem coupling_mulVec_of_ne (Q : Matrix ι ι ℝ) (W : ι × ι → ℝ) {x y : ι}
    (hxy : x ≠ y) :
    (coupling Q *ᵥ W) (x, y) = (Q *ᵥ fun z => W (z, y)) x + (Q *ᵥ fun w => W (x, w)) y := by
  simp [mulVec, dotProduct, coupling, hxy, Fintype.sum_prod_type, add_mul,
    Finset.sum_add_distrib]

/-- The coupled generator on the diagonal: the coordinates move together. -/
private theorem coupling_mulVec_diag (Q : Matrix ι ι ℝ) (W : ι × ι → ℝ) (x : ι) :
    (coupling Q *ᵥ W) (x, x) = (Q *ᵥ fun z => W (z, z)) x := by
  simp [mulVec, dotProduct, coupling, Fintype.sum_prod_type]

/-- The probability that the coupled chains have not met is nonincreasing in time. -/
private theorem coupling_offDiag_antitone {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (p : ι × ι) :
    (ctmcTransition (coupling Q) b *ᵥ offDiag) p ≤
      (ctmcTransition (coupling Q) a *ᵥ offDiag) p := by
  have hgen : ∀ q, (coupling Q *ᵥ offDiag) q ≤ (fun _ => (0 : ℝ)) q := by
    rintro ⟨x, y⟩
    by_cases hxy : x = y
    · subst hxy
      rw [coupling_mulVec_diag]
      simp [offDiag, mulVec, dotProduct]
    · rw [coupling_mulVec_of_ne Q _ hxy]
      have e1 : (Q *ᵥ fun z => offDiag (z, y)) x = -Q x y := by
        have : (fun z => offDiag (z, y)) = (fun _ => (1 : ℝ)) - Pi.single y 1 := by
          ext z; by_cases hz : z = y <;> simp [offDiag, hz]
        rw [this, mulVec_sub, Pi.sub_apply, mulVec_single_one]
        simp [mulVec, dotProduct, hQ.sum_row]
      have e2 : (Q *ᵥ fun w => offDiag (x, w)) y = -Q y x := by
        have : (fun w => offDiag (x, w)) = (fun _ => (1 : ℝ)) - Pi.single x 1 := by
          ext w; by_cases hw : x = w <;> simp [offDiag, hw, eq_comm]
        rw [this, mulVec_sub, Pi.sub_apply, mulVec_single_one]
        simp [mulVec, dotProduct, hQ.sum_row]
      rw [e1, e2]
      have := hQ.nonneg_of_ne hxy
      have := hQ.nonneg_of_ne (Ne.symm hxy)
      simp only
      linarith
  have := mulVec_le_add_of_generator_le (isRateMatrix_coupling hQ) hgen ha hab p (k := 0)
    (fun s hs => by simp [mulVec_const (isRateMatrix_coupling hQ)])
  simpa using this

private theorem mulVec_affine {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) (t a b : ℝ) (H : ι → ℝ)
    (i : ι) : (ctmcTransition Q t *ᵥ fun j => a * H j + b) i =
      a * (ctmcTransition Q t *ᵥ H) i + b := by
  have e : (fun j => a * H j + b) = a • H + fun _ => b := by ext j; simp
  rw [e, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, mulVec_const hQ, smul_eq_mul]

private theorem coupling_mulVec_affine {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) (t a d : ℝ)
    (F : ι → ℝ) (p : ι × ι) :
    (ctmcTransition (coupling Q) t *ᵥ fun q => a * F q.1 + a * F q.2 + d) p =
      a * (ctmcTransition Q t *ᵥ F) p.1 + a * (ctmcTransition Q t *ᵥ F) p.2 + d := by
  have e : (fun q : ι × ι => a * F q.1 + a * F q.2 + d) =
      a • (fun q : ι × ι => F q.1) + a • (fun q : ι × ι => F q.2) + fun _ => d := by
    ext q; simp
  rw [e, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, mulVec_const (isRateMatrix_coupling hQ), smul_eq_mul,
    smul_eq_mul, coupling_mulVec_fst hQ, coupling_mulVec_snd hQ]

/-! ### Total variation -/

omit [DecidableEq ι] in
private theorem tvDist_nonneg' (μ ν : ι → ℝ) : 0 ≤ tvDist μ ν := by
  unfold tvDist; positivity

omit [DecidableEq ι] in
private theorem tvDist_le_one {μ ν : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ i, 0 ≤ ν i)
    (hμ1 : ∑ i, μ i = 1) (hν1 : ∑ i, ν i = 1) : tvDist μ ν ≤ 1 := by
  unfold tvDist
  have h : ∑ i, |μ i - ν i| ≤ ∑ i, (μ i + ν i) := Finset.sum_le_sum fun i _ => by
    have := hμ i; have := hν i; exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [Finset.sum_add_distrib, hμ1, hν1] at h
  linarith

omit [DecidableEq ι] in
/-- For `μ` and `ν` of equal total mass, testing `μ - ν` against `0 ≤ f ≤ 1` bounds their total
variation from below. -/
private theorem sum_mul_sub_le_tvDist {μ ν f : ι → ℝ} (hsum : ∑ i, μ i = ∑ i, ν i)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) : ∑ i, f i * (μ i - ν i) ≤ tvDist μ ν := by
  unfold tvDist
  have h0 : ∑ i, (μ i - ν i) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
  have e : ∑ i, f i * (μ i - ν i) = ∑ i, (f i - 1 / 2) * (μ i - ν i) := by
    have : ∑ i, (f i - 1 / 2) * (μ i - ν i) =
        ∑ i, f i * (μ i - ν i) - 1 / 2 * ∑ i, (μ i - ν i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, h0]; ring
  rw [e, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h1 : |f i - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hf0 i], by linarith [hf1 i]⟩
  calc (f i - 1 / 2) * (μ i - ν i) ≤ |f i - 1 / 2| * |μ i - ν i| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ 1 / 2 * |μ i - ν i| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

omit [DecidableEq ι] in
/-- Total variation to a mixture is at most the mixture of total variations. -/
private theorem tvDist_mix_le {μ π : ι → ℝ} (ν : ι → ι → ℝ) (hπ : ∀ y, 0 ≤ π y)
    (hπ1 : ∑ y, π y = 1) :
    tvDist μ (fun z => ∑ y, π y * ν y z) ≤ ∑ y, π y * tvDist μ (ν y) := by
  unfold tvDist
  have h : ∀ z, |μ z - ∑ y, π y * ν y z| ≤ ∑ y, π y * |μ z - ν y z| := by
    intro z
    have e : μ z - ∑ y, π y * ν y z = ∑ y, π y * (μ z - ν y z) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [abs_mul, abs_of_nonneg (hπ y)]
  calc 1 / 2 * ∑ z, |μ z - ∑ y, π y * ν y z| ≤ 1 / 2 * ∑ z, ∑ y, π y * |μ z - ν y z| := by
        gcongr with z; exact h z
    _ = ∑ y, π y * (1 / 2 * ∑ z, |μ z - ν y z|) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

end Generic

/-! ### The SIS chain -/

/-- The upward jump rate `λ x (N - x) / N + ε (N - x)` from `x`. -/
private noncomputable def up (N : ℕ) (lam eps x : ℝ) : ℝ :=
  lam * x * ((N : ℝ) - x) / (N : ℝ) + eps * ((N : ℝ) - x)

private theorem sum_range_three (N k : ℕ) (hk : k ≤ N) (A B C : ℝ) (w : ℕ → ℝ) :
    ∑ j ∈ range (N + 1),
        (if j = k + 1 then A else if j + 1 = k then B else if j = k then C else 0) * w j =
      (if k < N then A * w (k + 1) else 0) + (if 0 < k then B * w (k - 1) else 0) +
        C * w k := by
  have hsplit : ∀ j, (if j = k + 1 then A else if j + 1 = k then B else if j = k then C else 0) *
      w j = ((if j = k + 1 then A * w j else 0) + (if j + 1 = k then B * w j else 0)) +
        (if j = k then C * w j else 0) := by
    intro j
    by_cases h1 : j = k + 1
    · have h2 : ¬ j + 1 = k := by omega
      have h3 : ¬ j = k := by omega
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
      ring
    · by_cases h2 : j + 1 = k
      · have h3 : ¬ j = k := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
        ring
      · simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
  congr 1
  · congr 1
    · by_cases h : k < N
      · simp [h, show k + 1 < N + 1 by omega]
      · simp [h, show ¬ k + 1 < N + 1 by omega]
    · cases k with
      | zero => simp
      | succ k => simp [show k < N + 1 by omega]
  · simp [show k < N + 1 by omega]

/-- The generator of the SIS chain applied to a function of the state:
`(Q v)(x) = up(x) (v(x+1) - v(x)) + μ x (v(x-1) - v(x))`. -/
private theorem sis_mulVec (N : ℕ) (lam mu eps : ℝ) (v : ℝ → ℝ) (i : Fin (N + 1)) :
    (sisRateMatrix N lam mu eps *ᵥ fun j => v ((j : ℕ) : ℝ)) i =
      up N lam eps ((i : ℕ) : ℝ) * (v (((i : ℕ) : ℝ) + 1) - v ((i : ℕ) : ℝ)) +
        mu * ((i : ℕ) : ℝ) * (v (((i : ℕ) : ℝ) - 1) - v ((i : ℕ) : ℝ)) := by
  obtain ⟨k, hk⟩ := i
  have hkN : k ≤ N := by omega
  set F : ℕ → ℝ := fun j => (if j = k + 1 then up N lam eps k else if j + 1 = k then mu * k
    else if j = k then -(up N lam eps k + mu * k) else 0) * v j with hF
  have e : ∀ j : Fin (N + 1),
      sisRateMatrix N lam mu eps ⟨k, hk⟩ j * v ((j : ℕ) : ℝ) = F (j : ℕ) := by
    intro j
    simp only [sisRateMatrix, hF, up, Fin.ext_iff]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun j _ => e j, Fin.sum_univ_eq_sum_range F (N + 1), hF,
    sum_range_three N k hkN]
  by_cases h1 : k < N
  · by_cases h2 : 0 < k
    · rw [ite_eq_left h1, ite_eq_left h2, Nat.cast_pred h2]
      push_cast
      ring
    · obtain rfl : k = 0 := by omega
      rw [ite_eq_left h1, ite_eq_right h2]
      push_cast
      ring_nf
  · obtain rfl : k = N := by omega
    have hup : up k lam eps (k : ℝ) = 0 := by simp [up]
    rw [ite_eq_right h1, hup]
    by_cases h2 : 0 < k
    · rw [ite_eq_left h2, Nat.cast_pred h2]
      ring
    · rw [ite_eq_right h2]
      obtain rfl : k = 0 := by omega
      simp

/-! ### The fluid-limit constants and the linearizing coordinate -/

/-- The constants of the fluid limit: `J = κ + λ x⋆`, `ε = x⋆ κ`, `λ x⋆ - κ = λ - μ - ε`, so
that `λ x (1 - x) + ε (1 - x) - μ x = (x⋆ - x) (κ + λ x)`. -/
private structure Prm (lam mu eps J xs κ : ℝ) : Prop where
  lam_pos : 0 < lam
  mu_pos : 0 < mu
  eps_pos : 0 < eps
  kap_pos : 0 < κ
  xs_pos : 0 < xs
  hJ : κ + lam * xs = J
  heps : xs * κ = eps
  hmu : lam * xs - κ = lam - mu - eps

private theorem prm_of {lam mu eps : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heps : 0 < eps) :
    Prm lam mu eps (cutoffJ lam mu eps) ((lam - mu - eps + cutoffJ lam mu eps) / (2 * lam))
      ((cutoffJ lam mu eps - lam + mu + eps) / 2) := by
  set J := cutoffJ lam mu eps with hJdef
  have hJ0 : 0 ≤ J := Real.sqrt_nonneg _
  have hle : 0 ≤ (lam - mu - eps) ^ 2 + 4 * lam * eps := by
    have := mul_pos hlam heps; nlinarith [sq_nonneg (lam - mu - eps)]
  have hJsq : J ^ 2 = (lam - mu - eps) ^ 2 + 4 * lam * eps := by
    rw [hJdef, cutoffJ, Real.sq_sqrt hle]
  have habs : |lam - mu - eps| < J :=
    abs_lt_of_sq_lt_sq (by have := mul_pos hlam heps; nlinarith) hJ0
  obtain ⟨h1, h2⟩ := abs_lt.1 habs
  refine ⟨hlam, hmu, heps, by linarith, div_pos (by linarith) (by linarith), ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; nlinarith
  · field_simp; ring

/-- The linearizing coordinate `G(x) = (N x⋆ - x) / (N κ + λ x)`. -/
private noncomputable def gfun (N : ℕ) (lam xs κ x : ℝ) : ℝ :=
  ((N : ℝ) * xs - x) / ((N : ℝ) * κ + lam * x)

section Analytic

variable {lam mu eps J xs κ : ℝ}

private theorem gfun_sub (hp : Prm lam mu eps J xs κ) (N : ℕ) {a b : ℝ}
    (ha : (N : ℝ) * κ + lam * a ≠ 0) (hb : (N : ℝ) * κ + lam * b ≠ 0) :
    gfun N lam xs κ a - gfun N lam xs κ b =
      (N : ℝ) * J * (b - a) / (((N : ℝ) * κ + lam * a) * ((N : ℝ) * κ + lam * b)) := by
  rw [gfun, gfun, div_sub_div _ _ ha hb, ← hp.hJ]
  congr 1
  ring

private theorem den_lower (hp : Prm lam mu eps J xs κ) {N : ℕ} (hNk : 2 * lam ≤ (N : ℝ) * κ)
    {u : ℝ} (hu : -1 ≤ u) : (N : ℝ) * κ / 2 ≤ (N : ℝ) * κ + lam * u := by
  nlinarith [hp.lam_pos]

private theorem den_upper (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 1 ≤ (N : ℝ)) {u : ℝ}
    (hu : u ≤ (N : ℝ) + 1) : (N : ℝ) * κ + lam * u ≤ (N : ℝ) * (κ + 2 * lam) := by
  nlinarith [hp.lam_pos]

private theorem up_eq (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 0 < (N : ℝ)) (x : ℝ) :
    up N lam eps x = mu * x + ((N : ℝ) * xs - x) * ((N : ℝ) * κ + lam * x) / N := by
  have hmu : mu = lam - eps - lam * xs + κ := by linarith [hp.hmu]
  rw [up, hmu, ← hp.heps]
  field_simp
  ring

private theorem up_nonneg (hp : Prm lam mu eps J xs κ) {N : ℕ} {x : ℝ} (hx0 : 0 ≤ x)
    (hxN : x ≤ N) : 0 ≤ up N lam eps x := by
  have := hp.lam_pos; have := hp.eps_pos
  unfold up
  have : 0 ≤ (N : ℝ) - x := by linarith
  positivity

private theorem up_le (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 0 < (N : ℝ)) {x : ℝ}
    (hx0 : 0 ≤ x) (hxN : x ≤ N) : up N lam eps x ≤ (lam + eps) * N := by
  have := hp.lam_pos; have := hp.eps_pos
  unfold up
  have h0 : x * ((N : ℝ) - x) ≤ N * N := by nlinarith
  have h1 : lam * x * ((N : ℝ) - x) / N ≤ lam * N := by
    rw [div_le_iff₀ hN]; nlinarith [mul_le_mul_of_nonneg_left h0 hp.lam_pos.le]
  nlinarith

private theorem up_add_ge (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 0 < (N : ℝ)) {x : ℝ}
    (hx0 : 0 ≤ x) (hxN : x ≤ N) : min eps mu * N ≤ up N lam eps x + mu * x := by
  have := hp.lam_pos; have := hp.eps_pos
  have h1 : 0 ≤ lam * x * ((N : ℝ) - x) / N := by
    have : 0 ≤ (N : ℝ) - x := by linarith
    positivity
  have h2 := min_le_left eps mu
  have h3 := min_le_right eps mu
  unfold up
  nlinarith

/-- For `N ≥ 1`, `Nκ ≥ 2λ` and `-1 ≤ u ≤ N`, the decrement `G(u) - G(u + 1)`
lies between `c₀ / N` and `c₁ / N`. -/
private theorem gfun_step (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 1 ≤ (N : ℝ))
    (hNk : 2 * lam ≤ (N : ℝ) * κ) {u : ℝ} (hu1 : -1 ≤ u) (huN : u ≤ N) :
    J / (κ + 2 * lam) ^ 2 / N ≤ gfun N lam xs κ u - gfun N lam xs κ (u + 1) ∧
      gfun N lam xs κ u - gfun N lam xs κ (u + 1) ≤ 4 * J / κ ^ 2 / N := by
  have hk := hp.kap_pos; have hl := hp.lam_pos
  have hJ : 0 < J := by rw [← hp.hJ]; nlinarith [hp.xs_pos]
  have hNpos : (0 : ℝ) < N := by linarith
  have d1 := den_lower hp hNk hu1
  have d2 := den_lower hp hNk (show -1 ≤ u + 1 by linarith)
  have d3 := den_upper hp hN (show u ≤ (N : ℝ) + 1 by linarith)
  have d4 := den_upper hp hN (show u + 1 ≤ (N : ℝ) + 1 by linarith)
  have p1 : 0 < (N : ℝ) * κ / 2 := by positivity
  rw [gfun_sub hp N (by linarith) (by linarith)]
  have e : (N : ℝ) * J * (u + 1 - u) = N * J := by ring
  rw [e]
  have hd1 : 0 < (N : ℝ) * κ + lam * u := by linarith
  have hd2 : 0 < (N : ℝ) * κ + lam * (u + 1) := by linarith
  constructor
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((N : ℝ) * κ + lam * u) * ((N : ℝ) * κ + lam * (u + 1)) ≤
        ((N : ℝ) * (κ + 2 * lam)) * ((N : ℝ) * (κ + 2 * lam)) :=
      mul_le_mul d3 d4 hd2.le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left this hJ.le]
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((N : ℝ) * κ / 2) * ((N : ℝ) * κ / 2) ≤
        ((N : ℝ) * κ + lam * u) * ((N : ℝ) * κ + lam * (u + 1)) :=
      mul_le_mul d1 d2 p1.le hd1.le
    nlinarith [mul_le_mul_of_nonneg_left this hJ.le]

/-- For `N ≥ 1` and `Nκ ≥ 2λ`, `G` is nonincreasing on `[-1, ∞)`. -/
private theorem gfun_anti (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 1 ≤ (N : ℝ))
    (hNk : 2 * lam ≤ (N : ℝ) * κ) {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) :
    gfun N lam xs κ b ≤ gfun N lam xs κ a := by
  have hk := hp.kap_pos
  have hJ : 0 < J := by rw [← hp.hJ]; nlinarith [hp.xs_pos, hp.lam_pos]
  have d1 := den_lower hp hNk ha
  have d2 := den_lower hp hNk (show -1 ≤ b by linarith)
  have hNpos : (0 : ℝ) < N := by linarith
  have p1 : 0 < (N : ℝ) * κ / 2 := by positivity
  have := gfun_sub hp N (a := a) (b := b) (by linarith) (by linarith)
  have hq : 0 ≤ (N : ℝ) * J * (b - a) /
      (((N : ℝ) * κ + lam * a) * ((N : ℝ) * κ + lam * b)) := by
    apply div_nonneg
    · have : (0 : ℝ) ≤ N := by linarith
      have : 0 ≤ b - a := by linarith
      positivity
    · nlinarith
  linarith

private theorem abs_gfun_le (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 1 ≤ (N : ℝ)) {x : ℝ}
    (hx0 : 0 ≤ x) (hxN : x ≤ N) : |gfun N lam xs κ x| ≤ (xs + 1) / κ := by
  have hk := hp.kap_pos; have hl := hp.lam_pos; have hx := hp.xs_pos
  have hNpos : (0 : ℝ) < N := by linarith
  have hD : (N : ℝ) * κ ≤ (N : ℝ) * κ + lam * x := by nlinarith
  rw [gfun, abs_div, abs_of_pos (by nlinarith : (0 : ℝ) < (N : ℝ) * κ + lam * x),
    div_le_div_iff₀ (by nlinarith) hk]
  have : |(N : ℝ) * xs - x| ≤ N * (xs + 1) := by
    rw [abs_le]; constructor <;> nlinarith
  nlinarith [abs_nonneg ((N : ℝ) * xs - x)]

/-- The constant `K₁` in the drift bound `Q G ≤ -J G + K₁ / N`. -/
private noncomputable def cK1 (lam mu eps J κ : ℝ) : ℝ :=
  2 * J * lam * (lam + eps + mu) / κ ^ 3

/-- The constant `K₂` in the drift bound `Q G² ≤ -2 J G² + K₂ / N`. -/
private noncomputable def cK2 (lam mu eps J xs κ : ℝ) : ℝ :=
  2 * ((xs + 1) / κ) * cK1 lam mu eps J κ + (lam + eps + mu) * (4 * J / κ ^ 2) ^ 2

private theorem cK1_pos (hp : Prm lam mu eps J xs κ) : 0 < cK1 lam mu eps J κ := by
  have hk := hp.kap_pos; have hl := hp.lam_pos; have hm := hp.mu_pos; have he := hp.eps_pos
  have hJ : 0 < J := by rw [← hp.hJ]; nlinarith [hp.xs_pos]
  unfold cK1; positivity

private theorem cK2_pos (hp : Prm lam mu eps J xs κ) : 0 < cK2 lam mu eps J xs κ := by
  have hk := hp.kap_pos; have hl := hp.lam_pos; have hm := hp.mu_pos; have he := hp.eps_pos
  have hx := hp.xs_pos
  have := cK1_pos hp
  unfold cK2; positivity

/-- The drift of `G`: `-J G ≤ Q G ≤ -J G + K₁ / N`. -/
private theorem qg_bounds (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 1 ≤ (N : ℝ))
    (hNk : 2 * lam ≤ (N : ℝ) * κ) {x : ℝ} (hx0 : 0 ≤ x) (hxN : x ≤ N) :
    -J * gfun N lam xs κ x ≤ up N lam eps x * (gfun N lam xs κ (x + 1) - gfun N lam xs κ x) +
        mu * x * (gfun N lam xs κ (x - 1) - gfun N lam xs κ x) ∧
      up N lam eps x * (gfun N lam xs κ (x + 1) - gfun N lam xs κ x) +
        mu * x * (gfun N lam xs κ (x - 1) - gfun N lam xs κ x) ≤
          -J * gfun N lam xs κ x + cK1 lam mu eps J κ / N := by
  have hk := hp.kap_pos; have hl := hp.lam_pos; have hm := hp.mu_pos; have he := hp.eps_pos
  have hJ : 0 < J := by rw [← hp.hJ]; nlinarith [hp.xs_pos]
  have hNpos : (0 : ℝ) < N := by linarith
  have hD0 : (N : ℝ) * κ ≤ (N : ℝ) * κ + lam * x := by nlinarith
  have hDm : (N : ℝ) * κ / 2 ≤ (N : ℝ) * κ + lam * (x - 1) := den_lower hp hNk (by linarith)
  have hDp : (N : ℝ) * κ ≤ (N : ℝ) * κ + lam * (x + 1) := by nlinarith
  have p0 : 0 < (N : ℝ) * κ := by positivity
  have p1 : 0 < (N : ℝ) * κ / 2 := by positivity
  have s1 : gfun N lam xs κ (x + 1) - gfun N lam xs κ x =
      -((N : ℝ) * J / (((N : ℝ) * κ + lam * (x + 1)) * ((N : ℝ) * κ + lam * x))) := by
    rw [gfun_sub hp N (by linarith) (by linarith)]; ring
  have s2 : gfun N lam xs κ (x - 1) - gfun N lam xs κ x =
      (N : ℝ) * J / (((N : ℝ) * κ + lam * (x - 1)) * ((N : ℝ) * κ + lam * x)) := by
    rw [gfun_sub hp N (by linarith) (by linarith)]; ring
  have hU0 := up_nonneg hp (N := N) hx0 hxN
  have hUle := up_le hp hNpos hx0 hxN
  have hV0 : 0 ≤ mu * x := by positivity
  set E := (N : ℝ) * J * lam * (up N lam eps x /
      (((N : ℝ) * κ + lam * x) ^ 2 * ((N : ℝ) * κ + lam * (x + 1))) +
      mu * x / (((N : ℝ) * κ + lam * (x - 1)) * ((N : ℝ) * κ + lam * x) ^ 2)) with hE
  have key : up N lam eps x * (gfun N lam xs κ (x + 1) - gfun N lam xs κ x) +
      mu * x * (gfun N lam xs κ (x - 1) - gfun N lam xs κ x) = -J * gfun N lam xs κ x + E := by
    rw [s1, s2, hE, up_eq hp hNpos x, gfun, ← hp.hJ]
    have h1 : (N : ℝ) * κ + lam * x ≠ 0 := by linarith
    have h2 : (N : ℝ) * κ + lam * (x + 1) ≠ 0 := by linarith
    have h3 : (N : ℝ) * κ + lam * (x - 1) ≠ 0 := by linarith
    field_simp
    ring
  rw [key]
  have hd1 : 0 < ((N : ℝ) * κ + lam * x) ^ 2 * ((N : ℝ) * κ + lam * (x + 1)) := by
    have : 0 < (N : ℝ) * κ + lam * x := by linarith
    have : 0 < (N : ℝ) * κ + lam * (x + 1) := by linarith
    positivity
  have hd2 : 0 < ((N : ℝ) * κ + lam * (x - 1)) * ((N : ℝ) * κ + lam * x) ^ 2 := by
    have : 0 < (N : ℝ) * κ + lam * x := by linarith
    have : 0 < (N : ℝ) * κ + lam * (x - 1) := by linarith
    positivity
  have hE0 : 0 ≤ E := by
    rw [hE]
    apply mul_nonneg (by positivity)
    exact add_nonneg (div_nonneg hU0 hd1.le) (div_nonneg hV0 hd2.le)
  refine ⟨by linarith, ?_⟩
  have hc : 0 < ((N : ℝ) * κ) ^ 2 * ((N : ℝ) * κ / 2) := by positivity
  have b1 : up N lam eps x / (((N : ℝ) * κ + lam * x) ^ 2 * ((N : ℝ) * κ + lam * (x + 1))) ≤
      up N lam eps x / (((N : ℝ) * κ) ^ 2 * ((N : ℝ) * κ / 2)) := by
    apply div_le_div_of_nonneg_left hU0 hc
    have : ((N : ℝ) * κ) ^ 2 ≤ ((N : ℝ) * κ + lam * x) ^ 2 := pow_le_pow_left₀ p0.le hD0 2
    exact mul_le_mul this (by linarith) p1.le (by positivity)
  have b2 : mu * x / (((N : ℝ) * κ + lam * (x - 1)) * ((N : ℝ) * κ + lam * x) ^ 2) ≤
      mu * x / (((N : ℝ) * κ) ^ 2 * ((N : ℝ) * κ / 2)) := by
    apply div_le_div_of_nonneg_left hV0 hc
    have : ((N : ℝ) * κ) ^ 2 ≤ ((N : ℝ) * κ + lam * x) ^ 2 := pow_le_pow_left₀ p0.le hD0 2
    have h := mul_le_mul hDm this (by positivity) (by linarith)
    calc ((N : ℝ) * κ) ^ 2 * ((N : ℝ) * κ / 2) = (N : ℝ) * κ / 2 * ((N : ℝ) * κ) ^ 2 := by ring
      _ ≤ _ := h
  have b3 : E ≤ (N : ℝ) * J * lam * ((lam + eps + mu) * N / (((N : ℝ) * κ) ^ 2 *
      ((N : ℝ) * κ / 2))) := by
    rw [hE]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc _ ≤ up N lam eps x / (((N : ℝ) * κ) ^ 2 * ((N : ℝ) * κ / 2)) +
          mu * x / (((N : ℝ) * κ) ^ 2 * ((N : ℝ) * κ / 2)) := add_le_add b1 b2
      _ = (up N lam eps x + mu * x) / (((N : ℝ) * κ) ^ 2 * ((N : ℝ) * κ / 2)) := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hc.le
        have := mul_le_mul_of_nonneg_left hxN hm.le
        linarith
  have b4 : (N : ℝ) * J * lam * ((lam + eps + mu) * N / (((N : ℝ) * κ) ^ 2 *
      ((N : ℝ) * κ / 2))) = cK1 lam mu eps J κ / N := by
    unfold cK1
    field_simp
  linarith

/-- The drift of `G²`: `Q G² ≤ -2 J G² + K₂ / N`. -/
private theorem qg2_le (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 1 ≤ (N : ℝ))
    (hNk : 2 * lam ≤ (N : ℝ) * κ) {x : ℝ} (hx0 : 0 ≤ x) (hxN : x ≤ N) :
    up N lam eps x * (gfun N lam xs κ (x + 1) ^ 2 - gfun N lam xs κ x ^ 2) +
        mu * x * (gfun N lam xs κ (x - 1) ^ 2 - gfun N lam xs κ x ^ 2) ≤
      -(2 * J) * gfun N lam xs κ x ^ 2 + cK2 lam mu eps J xs κ / N := by
  have hk := hp.kap_pos; have hl := hp.lam_pos; have hm := hp.mu_pos; have he := hp.eps_pos
  have hx := hp.xs_pos
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨q1, q2⟩ := qg_bounds hp hN hNk hx0 hxN
  obtain ⟨-, t1⟩ := gfun_step hp hN hNk (u := x) (by linarith) hxN
  obtain ⟨-, t2⟩ := gfun_step hp hN hNk (u := x - 1) (by linarith) (by linarith)
  rw [sub_add_cancel] at t2
  have t1' : 0 ≤ gfun N lam xs κ x - gfun N lam xs κ (x + 1) :=
    sub_nonneg.2 (gfun_anti hp hN hNk (by linarith) (by linarith))
  have t2' : 0 ≤ gfun N lam xs κ (x - 1) - gfun N lam xs κ x :=
    sub_nonneg.2 (gfun_anti hp hN hNk (by linarith) (by linarith))
  have hg := abs_gfun_le hp hN hx0 hxN
  have hU0 := up_nonneg hp (N := N) hx0 hxN
  have hUle := up_le hp hNpos hx0 hxN
  have hV0 : 0 ≤ mu * x := by positivity
  set g := gfun N lam xs κ x
  set a := gfun N lam xs κ (x + 1) - g with ha
  set b := gfun N lam xs κ (x - 1) - g with hb
  set c := 4 * J / κ ^ 2 / N with hc
  have e : up N lam eps x * (gfun N lam xs κ (x + 1) ^ 2 - g ^ 2) +
      mu * x * (gfun N lam xs κ (x - 1) ^ 2 - g ^ 2) =
      2 * g * (up N lam eps x * a + mu * x * b) + (up N lam eps x * a ^ 2 + mu * x * b ^ 2) := by
    rw [ha, hb]; ring
  rw [e]
  have ha2 : a ^ 2 ≤ c ^ 2 := sq_le_sq' (by rw [ha]; linarith) (by rw [ha]; linarith)
  have hb2 : b ^ 2 ≤ c ^ 2 := sq_le_sq' (by rw [hb]; linarith) (by rw [hb]; linarith)
  have hK1 := cK1_pos hp
  have f1 : 2 * g * (up N lam eps x * a + mu * x * b) ≤
      -(2 * J) * g ^ 2 + 2 * ((xs + 1) / κ) * (cK1 lam mu eps J κ / N) := by
    have hr0 : 0 ≤ up N lam eps x * a + mu * x * b + J * g := by linarith
    have hr1 : up N lam eps x * a + mu * x * b + J * g ≤ cK1 lam mu eps J κ / N := by linarith
    have : 2 * g * (up N lam eps x * a + mu * x * b + J * g) ≤
        2 * ((xs + 1) / κ) * (cK1 lam mu eps J κ / N) := by
      have h1 : g * (up N lam eps x * a + mu * x * b + J * g) ≤
          |g| * (up N lam eps x * a + mu * x * b + J * g) :=
        mul_le_mul_of_nonneg_right (le_abs_self g) hr0
      have h2 : |g| * (up N lam eps x * a + mu * x * b + J * g) ≤
          ((xs + 1) / κ) * (cK1 lam mu eps J κ / N) :=
        mul_le_mul hg hr1 hr0 (by positivity)
      linarith
    have e2 : 2 * g * (up N lam eps x * a + mu * x * b) =
        2 * g * (up N lam eps x * a + mu * x * b + J * g) - 2 * J * g ^ 2 := by ring
    rw [e2]
    linarith
  have f2 : up N lam eps x * a ^ 2 + mu * x * b ^ 2 ≤
      (lam + eps + mu) * (4 * J / κ ^ 2) ^ 2 / N := by
    have h1 : up N lam eps x * a ^ 2 + mu * x * b ^ 2 ≤ (up N lam eps x + mu * x) * c ^ 2 := by
      calc up N lam eps x * a ^ 2 + mu * x * b ^ 2 ≤ up N lam eps x * c ^ 2 + mu * x * c ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left ha2 hU0) (mul_le_mul_of_nonneg_left hb2 hV0)
        _ = (up N lam eps x + mu * x) * c ^ 2 := by ring
    have h2 : (up N lam eps x + mu * x) * c ^ 2 ≤ (lam + eps + mu) * N * c ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have := mul_le_mul_of_nonneg_left hxN hm.le
      linarith
    have h3 : (lam + eps + mu) * N * c ^ 2 = (lam + eps + mu) * (4 * J / κ ^ 2) ^ 2 / N := by
      rw [hc]; field_simp
    linarith
  have : cK2 lam mu eps J xs κ / N = 2 * ((xs + 1) / κ) * (cK1 lam mu eps J κ / N) +
      (lam + eps + mu) * (4 * J / κ ^ 2) ^ 2 / N := by
    unfold cK2; ring
  linarith

/-! ### The hitting estimate for the coupled chains -/

private theorem sqrt_sub_eq {a Δ : ℝ} (ha : 0 ≤ a) (hΔ : 0 < Δ) :
    Real.sqrt a - Real.sqrt Δ = (a - Δ) / (2 * Real.sqrt Δ) -
      (Real.sqrt a - Real.sqrt Δ) ^ 2 / (2 * Real.sqrt Δ) := by
  have hs : 0 < Real.sqrt Δ := Real.sqrt_pos.2 hΔ
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hΔ.le
  rw [div_sub_div_same, eq_div_iff (by positivity)]
  linear_combination h1 - h2

private theorem sq_sqrt_sub_ge {a Δ c M : ℝ} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) (hM : 0 < M)
    (haM : a ≤ 2 * M) (hΔM : Δ ≤ M) (hc0 : 0 ≤ c) (hc : c ≤ |a - Δ|) :
    c ^ 2 / (6 * M) ≤ (Real.sqrt a - Real.sqrt Δ) ^ 2 := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hΔ
  have e : (Real.sqrt a - Real.sqrt Δ) ^ 2 * (Real.sqrt a + Real.sqrt Δ) ^ 2 = (a - Δ) ^ 2 := by
    linear_combination (Real.sqrt a ^ 2 - Real.sqrt Δ ^ 2 + a - Δ) * (h1 - h2)
  have hle : (Real.sqrt a + Real.sqrt Δ) ^ 2 ≤ 6 * M := by
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt Δ)]
  have hc2 : c ^ 2 ≤ (a - Δ) ^ 2 := by
    rw [← sq_abs (a - Δ)]; exact pow_le_pow_left₀ hc0 hc 2
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg (Real.sqrt a - Real.sqrt Δ))]

/-- The square-root Lyapunov computation behind the hitting estimate. -/
private theorem hit_abstract {Δ a₁ a₂ a₃ a₄ u₁ u₂ u₃ u₄ k M : ℝ} (hΔ : 0 < Δ)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hu₃ : 0 ≤ u₃) (hu₄ : 0 ≤ u₄)
    (hS : u₁ * (a₁ - Δ) + u₂ * (a₂ - Δ) + u₃ * (a₃ - Δ) + u₄ * (a₄ - Δ) ≤ k) (hk : 0 ≤ k)
    (hM : 0 < M) :
    (M < Δ → u₁ * (√a₁ - √Δ) + u₂ * (√a₂ - √Δ) + u₃ * (√a₃ - √Δ) + u₄ * (√a₄ - √Δ) ≤
      k / (2 * √M)) ∧
    (∀ ν σ, Δ ≤ M → ν ≤ u₁ + u₂ → 0 ≤ σ → σ ≤ (√a₁ - √Δ) ^ 2 → σ ≤ (√a₂ - √Δ) ^ 2 →
      2 * k ≤ ν * σ →
      u₁ * (√a₁ - √Δ) + u₂ * (√a₂ - √Δ) + u₃ * (√a₃ - √Δ) + u₄ * (√a₄ - √Δ) ≤
        -(ν * σ) / (4 * √M)) := by
  have hs : 0 < √Δ := Real.sqrt_pos.2 hΔ
  have hsM : 0 < √M := Real.sqrt_pos.2 hM
  set S := u₁ * (a₁ - Δ) + u₂ * (a₂ - Δ) + u₃ * (a₃ - Δ) + u₄ * (a₄ - Δ) with hSdef
  set R := u₁ * (√a₁ - √Δ) ^ 2 + u₂ * (√a₂ - √Δ) ^ 2 + u₃ * (√a₃ - √Δ) ^ 2 +
    u₄ * (√a₄ - √Δ) ^ 2 with hR
  have e : u₁ * (√a₁ - √Δ) + u₂ * (√a₂ - √Δ) + u₃ * (√a₃ - √Δ) + u₄ * (√a₄ - √Δ) =
      (S - R) / (2 * √Δ) := by
    have h1 := sqrt_sub_eq ha₁ hΔ
    have h2 := sqrt_sub_eq ha₂ hΔ
    have h3 := sqrt_sub_eq ha₃ hΔ
    have h4 := sqrt_sub_eq ha₄ hΔ
    rw [hSdef, hR]
    linear_combination u₁ * h1 + u₂ * h2 + u₃ * h3 + u₄ * h4
  have hR0 : u₃ * (√a₃ - √Δ) ^ 2 + u₄ * (√a₄ - √Δ) ^ 2 ≥ 0 := by positivity
  have hR12 : 0 ≤ u₁ * (√a₁ - √Δ) ^ 2 + u₂ * (√a₂ - √Δ) ^ 2 := by positivity
  rw [e]
  constructor
  · intro hMΔ
    have hle : √M ≤ √Δ := Real.sqrt_le_sqrt hMΔ.le
    calc (S - R) / (2 * √Δ) ≤ k / (2 * √Δ) := by
          apply div_le_div_of_nonneg_right _ (by positivity); linarith
      _ ≤ k / (2 * √M) := by
          apply div_le_div_of_nonneg_left hk (by positivity); linarith
  · intro ν σ hΔM hν hσ0 hσ1 hσ2 hkν
    have hle : √Δ ≤ √M := Real.sqrt_le_sqrt hΔM
    have hR1 : ν * σ ≤ u₁ * (√a₁ - √Δ) ^ 2 + u₂ * (√a₂ - √Δ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hσ1 hu₁, mul_le_mul_of_nonneg_left hσ2 hu₂,
        mul_le_mul_of_nonneg_right hν hσ0]
    have hνσ : 0 ≤ ν * σ := by linarith
    have hnum : S - R ≤ -(ν * σ) / 2 := by linarith
    calc (S - R) / (2 * √Δ) ≤ (-(ν * σ) / 2) / (2 * √Δ) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = -(ν * σ) / (4 * √Δ) := by field_simp; ring
      _ ≤ -(ν * σ) / (4 * √M) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hνσ (by positivity) (by linarith)

/-- The coupled Lyapunov function `√|G(a) - G(b)|`. -/
private noncomputable def vfun (N : ℕ) (lam xs κ a b : ℝ) : ℝ :=
  √|gfun N lam xs κ a - gfun N lam xs κ b|

/-- The hitting estimate: off the diagonal, the coupled generator applied to `√|ΔG|` is at
most `-θ` when `|ΔG| ≤ M` and at most `η` otherwise. -/
private theorem hit_sis (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 1 ≤ (N : ℝ))
    (hNk : 2 * lam ≤ (N : ℝ) * κ) {M : ℝ} (hM : 0 < M) (hM1 : 4 * J / κ ^ 2 / N ≤ M)
    (hM2 : 12 * cK1 lam mu eps J κ * M ≤ min eps mu * (J / (κ + 2 * lam) ^ 2) ^ 2)
    {x y : ℕ} (hxy : x < y) (hy : y ≤ N) :
    up N lam eps x * (vfun N lam xs κ (x + 1) y - vfun N lam xs κ x y) +
        mu * x * (vfun N lam xs κ (x - 1) y - vfun N lam xs κ x y) +
        up N lam eps y * (vfun N lam xs κ x (y + 1) - vfun N lam xs κ x y) +
        mu * y * (vfun N lam xs κ x (y - 1) - vfun N lam xs κ x y) ≤
      if |gfun N lam xs κ x - gfun N lam xs κ y| ≤ M then
        -(min eps mu * N * ((J / (κ + 2 * lam) ^ 2 / N) ^ 2 / (6 * M))) / (4 * √M)
      else cK1 lam mu eps J κ / N / (2 * √M) := by
  have hk := hp.kap_pos; have hl := hp.lam_pos; have hm := hp.mu_pos; have he := hp.eps_pos
  have hJ : 0 < J := by rw [← hp.hJ]; nlinarith [hp.xs_pos]
  have hNpos : (0 : ℝ) < N := by linarith
  have hxy' : (x : ℝ) + 1 ≤ y := by exact_mod_cast hxy
  have hyN : (y : ℝ) ≤ N := by exact_mod_cast hy
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hxN : (x : ℝ) ≤ N := by linarith
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  set g := gfun N lam xs κ with hg
  obtain ⟨st1, st1'⟩ := gfun_step hp hN hNk (u := x) (by linarith) hxN
  obtain ⟨st2, st2'⟩ := gfun_step hp hN hNk (u := (x : ℝ) - 1) (by linarith) (by linarith)
  rw [sub_add_cancel] at st2 st2'
  have A1 : g y ≤ g (x + 1) := gfun_anti hp hN hNk (by linarith) hxy'
  have A2 : g y ≤ g (x - 1) := gfun_anti hp hN hNk (by linarith) (by linarith)
  have A3 : g (y + 1) ≤ g x := gfun_anti hp hN hNk (by linarith) (by linarith)
  have A4 : g (y - 1) ≤ g x := gfun_anti hp hN hNk (by linarith) (by linarith)
  have hc0 : 0 < J / (κ + 2 * lam) ^ 2 / N := by positivity
  have hΔ : 0 < g x - g y := by linarith
  have v0 : vfun N lam xs κ x y = √(g x - g y) := by rw [vfun, abs_of_pos hΔ]
  have v1 : vfun N lam xs κ (x + 1) y = √(g (x + 1) - g y) := by
    rw [vfun, abs_of_nonneg (by linarith)]
  have v2 : vfun N lam xs κ (x - 1) y = √(g (x - 1) - g y) := by
    rw [vfun, abs_of_nonneg (by linarith)]
  have v3 : vfun N lam xs κ x (y + 1) = √(g x - g (y + 1)) := by
    rw [vfun, abs_of_nonneg (by linarith)]
  have v4 : vfun N lam xs κ x (y - 1) = √(g x - g (y - 1)) := by
    rw [vfun, abs_of_nonneg (by linarith)]
  rw [v0, v1, v2, v3, v4, abs_of_pos hΔ]
  obtain ⟨-, qx⟩ := qg_bounds hp hN hNk hx0 hxN
  obtain ⟨qy, -⟩ := qg_bounds hp hN hNk hy0 hyN
  have hK1 := cK1_pos hp
  have hS : up N lam eps x * ((g (x + 1) - g y) - (g x - g y)) +
      mu * x * ((g (x - 1) - g y) - (g x - g y)) +
      up N lam eps y * ((g x - g (y + 1)) - (g x - g y)) +
      mu * y * ((g x - g (y - 1)) - (g x - g y)) ≤ cK1 lam mu eps J κ / N := by
    have e : up N lam eps x * ((g (x + 1) - g y) - (g x - g y)) +
        mu * x * ((g (x - 1) - g y) - (g x - g y)) +
        up N lam eps y * ((g x - g (y + 1)) - (g x - g y)) +
        mu * y * ((g x - g (y - 1)) - (g x - g y)) =
        (up N lam eps x * (g (x + 1) - g x) + mu * x * (g (x - 1) - g x)) -
          (up N lam eps y * (g (y + 1) - g y) + mu * y * (g (y - 1) - g y)) := by ring
    rw [e]
    nlinarith
  have H := hit_abstract hΔ (by linarith : (0 : ℝ) ≤ g (x + 1) - g y)
    (by linarith : (0 : ℝ) ≤ g (x - 1) - g y) (by linarith : (0 : ℝ) ≤ g x - g (y + 1))
    (by linarith : (0 : ℝ) ≤ g x - g (y - 1)) (up_nonneg hp hx0 hxN)
    (by positivity : (0 : ℝ) ≤ mu * x) (up_nonneg hp hy0 hyN) (by positivity : (0 : ℝ) ≤ mu * y)
    hS (by positivity) hM
  split_ifs with hΔM
  · refine H.2 _ _ hΔM (up_add_ge hp hNpos hx0 hxN) (by positivity) ?_ ?_ ?_
    · refine sq_sqrt_sub_ge (by linarith) hΔ.le hM (by linarith) hΔM hc0.le ?_
      rw [abs_of_nonpos (by linarith)]; linarith
    · refine sq_sqrt_sub_ge (by linarith) hΔ.le hM (by linarith) hΔM hc0.le ?_
      rw [abs_of_nonneg (by linarith)]; linarith
    · have e : min eps mu * N * ((J / (κ + 2 * lam) ^ 2 / N) ^ 2 / (6 * M)) =
          min eps mu * (J / (κ + 2 * lam) ^ 2) ^ 2 / (6 * M * N) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      have : 2 * (cK1 lam mu eps J κ / N) * (6 * M * N) = 12 * cK1 lam mu eps J κ * M := by
        field_simp; ring
      linarith
  · exact H.1 (lt_of_not_ge hΔM)

/-! ### Matrix-level drift bounds -/

private theorem fin_cast_le {N : ℕ} (i : Fin (N + 1)) : ((i : ℕ) : ℝ) ≤ N := by
  have := i.isLt
  exact_mod_cast Nat.lt_succ_iff.1 this

private theorem gen_neg_g (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 1 ≤ (N : ℝ))
    (hNk : 2 * lam ≤ (N : ℝ) * κ) (i : Fin (N + 1)) :
    (sisRateMatrix N lam mu eps *ᵥ fun j => -gfun N lam xs κ ((j : ℕ) : ℝ)) i ≤
      -J * (-gfun N lam xs κ ((i : ℕ) : ℝ)) + 0 := by
  rw [sis_mulVec N lam mu eps (fun r => -gfun N lam xs κ r) i]
  obtain ⟨h, -⟩ := qg_bounds hp hN hNk (Nat.cast_nonneg _) (fin_cast_le i)
  linarith

private theorem gen_g_sq (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 1 ≤ (N : ℝ))
    (hNk : 2 * lam ≤ (N : ℝ) * κ) (i : Fin (N + 1)) :
    (sisRateMatrix N lam mu eps *ᵥ fun j => gfun N lam xs κ ((j : ℕ) : ℝ) ^ 2) i ≤
      -(2 * J) * gfun N lam xs κ ((i : ℕ) : ℝ) ^ 2 + cK2 lam mu eps J xs κ / N := by
  rw [sis_mulVec N lam mu eps (fun r => gfun N lam xs κ r ^ 2) i]
  exact qg2_le hp hN hNk (Nat.cast_nonneg _) (fin_cast_le i)

/-- The coupled generator applied to `√|ΔG|` is at most `-θ` off the diagonal, plus `θ + η`
where `|ΔG| > M`. -/
private theorem coupled_drift (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 1 ≤ (N : ℝ))
    (hNk : 2 * lam ≤ (N : ℝ) * κ) {M : ℝ} (hM : 0 < M) (hM1 : 4 * J / κ ^ 2 / N ≤ M)
    (hM2 : 12 * cK1 lam mu eps J κ * M ≤ min eps mu * (J / (κ + 2 * lam) ^ 2) ^ 2)
    (p : Fin (N + 1) × Fin (N + 1)) :
    (coupling (sisRateMatrix N lam mu eps) *ᵥ
        fun q => vfun N lam xs κ ((q.1 : ℕ) : ℝ) ((q.2 : ℕ) : ℝ)) p ≤
      -((min eps mu * N * ((J / (κ + 2 * lam) ^ 2 / N) ^ 2 / (6 * M))) / (4 * √M)) *
          offDiag p +
        ((min eps mu * N * ((J / (κ + 2 * lam) ^ 2 / N) ^ 2 / (6 * M))) / (4 * √M) +
          cK1 lam mu eps J κ / N / (2 * √M)) *
          (if M < |gfun N lam xs κ ((p.1 : ℕ) : ℝ) - gfun N lam xs κ ((p.2 : ℕ) : ℝ)| then 1
            else 0) := by
  obtain ⟨x, y⟩ := p
  by_cases hxy : x = y
  · subst hxy
    rw [coupling_mulVec_diag]
    have : (fun z : Fin (N + 1) => vfun N lam xs κ ((z : ℕ) : ℝ) ((z : ℕ) : ℝ)) = 0 := by
      ext z; simp [vfun]
    simp only [this, mulVec_zero, Pi.zero_apply, offDiag, sub_self, abs_zero,
      not_lt.2 hM.le, ite_false, ite_true, mul_zero, add_zero, le_refl]
  · rw [coupling_mulVec_of_ne _ _ hxy]
    simp only
    rw [sis_mulVec N lam mu eps (fun r => vfun N lam xs κ r ((y : ℕ) : ℝ)) x,
      sis_mulVec N lam mu eps (fun r => vfun N lam xs κ ((x : ℕ) : ℝ) r) y]
    simp only [offDiag, hxy, ite_false]
    have hyN := Nat.lt_succ_iff.1 y.isLt
    have hxN := Nat.lt_succ_iff.1 x.isLt
    have hne : (x : ℕ) ≠ (y : ℕ) := fun h => hxy (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have H := hit_sis hp hN hNk hM hM1 hM2 hlt hyN
      rw [neg_div] at H
      split_ifs at H ⊢ with h1 h2 h2
      · exact absurd h1 (not_lt.2 h2)
      · linarith
      · linarith
      · exact absurd (lt_of_not_ge h2) h1
    · have H := hit_sis hp hN hNk hM hM1 hM2 hlt hxN
      have hs : ∀ a b, vfun N lam xs κ a b = vfun N lam xs κ b a := by
        intro a b; rw [vfun, vfun, abs_sub_comm]
      rw [abs_sub_comm, neg_div] at H
      rw [hs (((x : ℕ) : ℝ) + 1), hs (((x : ℕ) : ℝ) - 1), hs ((x : ℕ) : ℝ) ((y : ℕ) : ℝ),
        hs _ (((y : ℕ) : ℝ) + 1), hs _ (((y : ℕ) : ℝ) - 1)]
      split_ifs at H ⊢ with h1 h2 h2
      · exact absurd h1 (not_lt.2 h2)
      · linarith
      · linarith
      · exact absurd (lt_of_not_ge h2) h1

end Analytic

/-! ### The stationary law -/

/-- Unnormalized stationary weights from detailed balance:
`w (k + 1) μ (k + 1) = w k up(k)`. -/
private noncomputable def wgt (N : ℕ) (lam mu eps : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => wgt N lam mu eps k * up N lam eps k / (mu * ((k : ℝ) + 1))

/-- The stationary law of the SIS chain. -/
private noncomputable def statDist (N : ℕ) (lam mu eps : ℝ) (x : Fin (N + 1)) : ℝ :=
  wgt N lam mu eps x / ∑ y : Fin (N + 1), wgt N lam mu eps y

private theorem wgt_pos {lam mu eps : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heps : 0 < eps)
    {N : ℕ} : ∀ k, k ≤ N → 0 < wgt N lam mu eps k
  | 0, _ => by simp [wgt]
  | k + 1, hk => by
    have h := wgt_pos hlam hmu heps (N := N) k (by omega)
    have hkN : (k : ℝ) < N := by exact_mod_cast (show k < N by omega)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hup : 0 < up N lam eps k := by
      unfold up
      have : 0 ≤ lam * (k : ℝ) * ((N : ℝ) - k) / N := by
        have : 0 ≤ (N : ℝ) - k := by linarith
        positivity
      nlinarith
    rw [wgt]
    exact div_pos (mul_pos h hup) (by positivity)

private theorem wgt_balance {lam mu eps : ℝ} (hmu : 0 < mu) (N k : ℕ) :
    wgt N lam mu eps (k + 1) * (mu * ((k : ℝ) + 1)) = wgt N lam mu eps k * up N lam eps k := by
  have : mu * ((k : ℝ) + 1) ≠ 0 := by positivity
  simp only [wgt]
  field_simp

private theorem wgt_detailed {lam mu eps : ℝ} (hmu : 0 < mu) (N : ℕ) (i j : Fin (N + 1)) :
    wgt N lam mu eps i * sisRateMatrix N lam mu eps i j =
      wgt N lam mu eps j * sisRateMatrix N lam mu eps j i := by
  have key : ∀ a b : Fin (N + 1), (b : ℕ) = (a : ℕ) + 1 →
      wgt N lam mu eps a * sisRateMatrix N lam mu eps a b =
        wgt N lam mu eps b * sisRateMatrix N lam mu eps b a := by
    intro a b hab
    have h2 : ¬ (a : ℕ) = (b : ℕ) + 1 := by omega
    have h3 : (a : ℕ) + 1 = (b : ℕ) := hab.symm
    simp only [sisRateMatrix]
    rw [ite_eq_left hab, ite_eq_right h2, ite_eq_left h3]
    have := wgt_balance (lam := lam) (eps := eps) hmu N a
    rw [hab]
    push_cast
    unfold up at this
    linarith
  by_cases h1 : (j : ℕ) = (i : ℕ) + 1
  · exact key i j h1
  · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
    · exact (key j i h2).symm
    · by_cases h3 : i = j
      · subst h3; rfl
      · have h4 : ¬ (j : ℕ) + 1 = (i : ℕ) := by omega
        have h5 : ¬ (i : ℕ) + 1 = (j : ℕ) := by omega
        simp only [sisRateMatrix]
        rw [ite_eq_right h1, ite_eq_right h4, ite_eq_right (Ne.symm h3), ite_eq_right h2,
          ite_eq_right h5, ite_eq_right h3]
        ring

private theorem wgt_sum_pos {lam mu eps : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heps : 0 < eps)
    (N : ℕ) : 0 < ∑ y : Fin (N + 1), wgt N lam mu eps y :=
  Finset.sum_pos (fun y _ => wgt_pos hlam hmu heps _ (Nat.lt_succ_iff.1 y.isLt))
    Finset.univ_nonempty

private theorem statDist_nonneg {lam mu eps : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (heps : 0 < eps) (N : ℕ) (x : Fin (N + 1)) : 0 ≤ statDist N lam mu eps x :=
  div_nonneg (wgt_pos hlam hmu heps _ (Nat.lt_succ_iff.1 x.isLt)).le
    (wgt_sum_pos hlam hmu heps N).le

private theorem statDist_sum {lam mu eps : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (heps : 0 < eps) (N : ℕ) : ∑ x, statDist N lam mu eps x = 1 := by
  simp only [statDist, ← Finset.sum_div]
  exact div_self (wgt_sum_pos hlam hmu heps N).ne'

private theorem statDist_stationary {lam mu eps : ℝ} (hmu : 0 < mu) {N : ℕ}
    (hQ : IsRateMatrix (sisRateMatrix N lam mu eps)) :
    statDist N lam mu eps ᵥ* sisRateMatrix N lam mu eps = 0 := by
  ext j
  simp only [vecMul, dotProduct, Pi.zero_apply, statDist]
  have h : ∀ i : Fin (N + 1), wgt N lam mu eps i / (∑ y : Fin (N + 1), wgt N lam mu eps y) *
      sisRateMatrix N lam mu eps i j = wgt N lam mu eps j /
        (∑ y : Fin (N + 1), wgt N lam mu eps y) * sisRateMatrix N lam mu eps j i := by
    intro i
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, wgt_detailed hmu N i j]
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, hQ.sum_row, mul_zero]

/-! ### Moment bounds for the semigroup -/

section Moments

variable {lam mu eps J xs κ : ℝ}

private theorem gfun_zero {N : ℕ} (hN : 0 < (N : ℝ)) (hp : Prm lam mu eps J xs κ) :
    gfun N lam xs κ 0 = xs / κ := by
  have := hp.kap_pos
  rw [gfun]; field_simp; ring

/-- First moment of `G` from below: `P_t G ≥ e^{-J t} G`. -/
private theorem mulVec_g_ge (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 1 ≤ (N : ℝ))
    (hNk : 2 * lam ≤ (N : ℝ) * κ) (hQ : IsRateMatrix (sisRateMatrix N lam mu eps)) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin (N + 1)) :
    Real.exp (-J * t) * gfun N lam xs κ ((i : ℕ) : ℝ) ≤
      (ctmcTransition (sisRateMatrix N lam mu eps) t *ᵥ
        fun j => gfun N lam xs κ ((j : ℕ) : ℝ)) i := by
  have hJ : 0 < J := by rw [← hp.hJ]; nlinarith [hp.xs_pos, hp.lam_pos, hp.kap_pos]
  have h := mulVec_le_of_generator_le hQ hJ le_rfl (gen_neg_g hp hN hNk) ht i
  have e : (fun j : Fin (N + 1) => -gfun N lam xs κ ((j : ℕ) : ℝ)) =
      -(fun j : Fin (N + 1) => gfun N lam xs κ ((j : ℕ) : ℝ)) := rfl
  rw [e, mulVec_neg, Pi.neg_apply, zero_div, add_zero] at h
  linarith

/-- Second moment of `G`: `P_t G² ≤ e^{-2 J t} G² + K₂ / (2 J N)`. -/
private theorem mulVec_g_sq_le (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 1 ≤ (N : ℝ))
    (hNk : 2 * lam ≤ (N : ℝ) * κ) (hQ : IsRateMatrix (sisRateMatrix N lam mu eps)) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin (N + 1)) :
    (ctmcTransition (sisRateMatrix N lam mu eps) t *ᵥ
        fun j => gfun N lam xs κ ((j : ℕ) : ℝ) ^ 2) i ≤
      Real.exp (-(2 * J) * t) * gfun N lam xs κ ((i : ℕ) : ℝ) ^ 2 +
        cK2 lam mu eps J xs κ / N / (2 * J) := by
  have hJ : 0 < J := by rw [← hp.hJ]; nlinarith [hp.xs_pos, hp.lam_pos, hp.kap_pos]
  have hN0 : (0 : ℝ) < N := by linarith
  exact mulVec_le_of_generator_le hQ (by positivity)
    (div_nonneg (cK2_pos hp).le hN0.le) (gen_g_sq hp hN hNk) ht i

/-- Second moment of `G` under a stationary law. -/
private theorem stat_g_sq_le (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 1 ≤ (N : ℝ))
    (hNk : 2 * lam ≤ (N : ℝ) * κ) {π : Fin (N + 1) → ℝ} (hπ0 : ∀ x, 0 ≤ π x)
    (hπ1 : ∑ x, π x = 1) (hπQ : π ᵥ* sisRateMatrix N lam mu eps = 0) :
    ∑ y, π y * gfun N lam xs κ ((y : ℕ) : ℝ) ^ 2 ≤ cK2 lam mu eps J xs κ / N / (2 * J) := by
  have hJ : 0 < J := by rw [← hp.hJ]; nlinarith [hp.xs_pos, hp.lam_pos, hp.kap_pos]
  have h0 := dotProduct_mulVec_eq_zero hπQ fun j => gfun N lam xs κ ((j : ℕ) : ℝ) ^ 2
  have h1 : ∑ x, π x * (sisRateMatrix N lam mu eps *ᵥ
      fun j => gfun N lam xs κ ((j : ℕ) : ℝ) ^ 2) x ≤
      ∑ x, π x * (-(2 * J) * gfun N lam xs κ ((x : ℕ) : ℝ) ^ 2 +
        cK2 lam mu eps J xs κ / N) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (gen_g_sq hp hN hNk x) (hπ0 x)
  have e : ∑ x, π x * (-(2 * J) * gfun N lam xs κ ((x : ℕ) : ℝ) ^ 2 +
      cK2 lam mu eps J xs κ / N) = -(2 * J) * ∑ y, π y * gfun N lam xs κ ((y : ℕ) : ℝ) ^ 2 +
        cK2 lam mu eps J xs κ / N := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ1, one_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h0, e] at h1
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Lower bound.** Use `G` to bound the total variation distance from stationarity
from below for the chain started at `0`. -/
private theorem lower_bound_N (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 1 ≤ (N : ℝ))
    (hNk : 2 * lam ≤ (N : ℝ) * κ) (hQ : IsRateMatrix (sisRateMatrix N lam mu eps))
    {π : Fin (N + 1) → ℝ} (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    (hπQ : π ᵥ* sisRateMatrix N lam mu eps = 0) {t : ℝ} (ht : 0 ≤ t) :
    1 - 4 * cK2 lam mu eps J xs κ / (J * N * (Real.exp (-J * t) * (xs / κ)) ^ 2) ≤
      tvDist (fun y => ctmcTransition (sisRateMatrix N lam mu eps) t 0 y) π := by
  have hJ : 0 < J := by rw [← hp.hJ]; nlinarith [hp.xs_pos, hp.lam_pos, hp.kap_pos]
  have hN0 : (0 : ℝ) < N := by linarith
  have hk := hp.kap_pos; have hx := hp.xs_pos
  set P := ctmcTransition (sisRateMatrix N lam mu eps) t with hP
  set G : Fin (N + 1) → ℝ := fun j => gfun N lam xs κ ((j : ℕ) : ℝ) with hG
  set K := cK2 lam mu eps J xs κ / N / (2 * J) with hK
  have hG0 : G 0 = xs / κ := by
    simp only [hG, Fin.val_zero, Nat.cast_zero]; exact gfun_zero hN0 hp
  set m := Real.exp (-J * t) * (xs / κ) with hm
  have hm0 : 0 < m := by positivity
  set τ := m / 2 with hτ
  have hτ0 : 0 < τ := by positivity
  have h1 : m ≤ (P *ᵥ G) 0 := by
    have := mulVec_g_ge hp hN hNk hQ ht 0
    simp only [Fin.val_zero, Nat.cast_zero, gfun_zero hN0 hp] at this
    exact this
  have h2 : (P *ᵥ fun j => G j ^ 2) 0 ≤ m ^ 2 + K := by
    have := mulVec_g_sq_le hp hN hNk hQ ht 0
    have e : Real.exp (-(2 * J) * t) = Real.exp (-J * t) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [e] at this
    have : Real.exp (-J * t) ^ 2 * gfun N lam xs κ (((0 : Fin (N + 1)) : ℕ) : ℝ) ^ 2 = m ^ 2 := by
      rw [hm]; simp only [Fin.val_zero, Nat.cast_zero, gfun_zero hN0 hp]; ring
    linarith
  have h3 := stat_g_sq_le hp hN hNk hπ0 hπ1 hπQ
  have hμ1 : ∑ y, P 0 y = 1 := hQ.sum_ctmcTransition t 0
  have hμ0 : ∀ y, 0 ≤ P 0 y := hQ.ctmcTransition_nonneg ht 0
  set f : Fin (N + 1) → ℝ := fun y => if τ ≤ G y then 1 else 0 with hf
  have hf0 : ∀ y, 0 ≤ f y := fun y => by simp only [hf]; split_ifs <;> norm_num
  have hf1 : ∀ y, f y ≤ 1 := fun y => by simp only [hf]; split_ifs <;> norm_num
  have htv := sum_mul_sub_le_tvDist (μ := fun y => P 0 y) (ν := π) (by rw [hμ1, hπ1]) hf0 hf1
  -- the mass of `P_t(0, ·)` below the threshold
  have hA : ∀ y, 1 - (G y - m) ^ 2 / τ ^ 2 ≤ f y := by
    intro y
    simp only [hf]
    split_ifs with hy
    · have : 0 ≤ (G y - m) ^ 2 / τ ^ 2 := by positivity
      linarith
    · rw [sub_nonpos, le_div_iff₀ (by positivity), one_mul]
      have : τ < m - G y := by rw [hτ]; linarith
      nlinarith
  have hB : ∀ y, f y ≤ G y ^ 2 / τ ^ 2 := by
    intro y
    simp only [hf]
    split_ifs with hy
    · rw [le_div_iff₀ (by positivity), one_mul]; nlinarith
    · positivity
  have hS1 : ∑ y, P 0 y * (G y - m) ^ 2 ≤ K := by
    have e : ∑ y, P 0 y * (G y - m) ^ 2 =
        ∑ y, P 0 y * G y ^ 2 - 2 * m * ∑ y, P 0 y * G y + m ^ 2 * ∑ y, P 0 y := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have e1 : ∑ y, P 0 y * G y = (P *ᵥ G) 0 := rfl
    have e2 : ∑ y, P 0 y * G y ^ 2 = (P *ᵥ fun j => G j ^ 2) 0 := rfl
    rw [e, e1, e2, hμ1]
    nlinarith
  have hmass1 : 1 - K / τ ^ 2 ≤ ∑ y, f y * P 0 y := by
    calc 1 - K / τ ^ 2 ≤ 1 - (∑ y, P 0 y * (G y - m) ^ 2) / τ ^ 2 := by
          gcongr
      _ = ∑ y, (1 - (G y - m) ^ 2 / τ ^ 2) * P 0 y := by
          simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hμ1, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ y, f y * P 0 y :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hA y) (hμ0 y)
  have hmass2 : ∑ y, f y * π y ≤ K / τ ^ 2 := by
    calc ∑ y, f y * π y ≤ ∑ y, G y ^ 2 / τ ^ 2 * π y :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hB y) (hπ0 y)
      _ = (∑ y, π y * G y ^ 2) / τ ^ 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ K / τ ^ 2 := by gcongr
  have hsplit : ∑ y, f y * (P 0 y - π y) = ∑ y, f y * P 0 y - ∑ y, f y * π y := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y _ => by ring
  have hfin : 4 * cK2 lam mu eps J xs κ / (J * N * m ^ 2) = 2 * (K / τ ^ 2) := by
    rw [hK, hτ]; field_simp; ring
  rw [hfin]
  have := htv
  rw [hsplit] at this
  linarith

private theorem sqrt_le_amgm {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) : √a ≤ (a / s + s) / 2 := by
  have h1 := Real.sq_sqrt ha
  have h2 := sq_nonneg (√a - s)
  rw [div_add' _ _ _ hs.ne', div_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- The final arithmetic of the upper bound. -/
private theorem ub_alg {N M A sN sM c m c0 r p η : ℝ} (hN : N = sN ^ 2) (hM : M = sM ^ 2)
    (hA : A = sM ^ 2 * sN) (hsN : 0 < sN) (hsM : 0 < sM) (hm : 0 < m) (hc0 : 0 < c0)
    (hr : 0 < r) (hc : 0 ≤ c)
    (hη : η ≤ m * N * ((c0 / N) ^ 2 / (6 * M)) / (4 * sM))
    (h : m * N * ((c0 / N) ^ 2 / (6 * M)) / (4 * sM) * r * p ≤
      c / (2 * sN * sM) + sM / 2 + r * (m * N * ((c0 / N) ^ 2 / (6 * M)) / (4 * sM) + η) * c / A) :
    p ≤ 12 * A * (c + A) / (m * c0 ^ 2 * r) + 2 * c / A := by
  subst hN hM hA
  set θ := m * sN ^ 2 * ((c0 / sN ^ 2) ^ 2 / (6 * sM ^ 2)) / (4 * sM) with hθ
  have hθ0 : 0 < θ := by positivity
  have hX : c / (2 * sN * sM) + sM / 2 = θ * (12 * (sM ^ 2 * sN) * (c + sM ^ 2 * sN) /
      (m * c0 ^ 2)) := by
    rw [hθ]; field_simp; ring
  rw [hX] at h
  have h2 : r * (θ + η) * c / (sM ^ 2 * sN) ≤ r * (2 * θ) * c / (sM ^ 2 * sN) := by
    gcongr; linarith
  have h3 : θ * r * p ≤ θ * r * (12 * (sM ^ 2 * sN) * (c + sM ^ 2 * sN) / (m * c0 ^ 2 * r) +
      2 * c / (sM ^ 2 * sN)) := by
    have e : θ * r * (12 * (sM ^ 2 * sN) * (c + sM ^ 2 * sN) / (m * c0 ^ 2 * r) +
        2 * c / (sM ^ 2 * sN)) = θ * (12 * (sM ^ 2 * sN) * (c + sM ^ 2 * sN) / (m * c0 ^ 2)) +
          r * (2 * θ) * c / (sM ^ 2 * sN) := by
      field_simp
    rw [e]; linarith
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- The constant `C₂` with `P_s G² ≤ C₂ / N` after the cutoff time. -/
private noncomputable def cC (lam mu eps J xs κ : ℝ) : ℝ :=
  ((xs + 1) / κ) ^ 2 + cK2 lam mu eps J xs κ / (2 * J)

/-- **Upper bound.** For `e^{-2 J t₁} ≤ 1 / N` and the size conditions below, coupling
bounds the total variation distance between any two transition rows at time `t₁ + r`. -/
private theorem upper_bound_N (hp : Prm lam mu eps J xs κ) {N : ℕ} (hN : 1 ≤ (N : ℝ))
    (hNk : 2 * lam ≤ (N : ℝ) * κ) (hQ : IsRateMatrix (sisRateMatrix N lam mu eps))
    {A r t₁ : ℝ} (hA : 1 ≤ A) (hr : 0 < r) (ht₁ : 0 ≤ t₁)
    (he : Real.exp (-(2 * J) * t₁) ≤ 1 / N) (hM1 : 4 * J / κ ^ 2 / N ≤ A / √N)
    (hM2 : 12 * cK1 lam mu eps J κ * (A / √N) ≤ min eps mu * (J / (κ + 2 * lam) ^ 2) ^ 2)
    (x y : Fin (N + 1)) :
    tvDist (fun z => ctmcTransition (sisRateMatrix N lam mu eps) (t₁ + r) x z)
        (fun z => ctmcTransition (sisRateMatrix N lam mu eps) (t₁ + r) y z) ≤
      12 * A * (cC lam mu eps J xs κ + 1 + A) /
          (min eps mu * (J / (κ + 2 * lam) ^ 2) ^ 2 * r) +
        2 * (cC lam mu eps J xs κ + 1) / A := by
  have hJ : 0 < J := by rw [← hp.hJ]; nlinarith [hp.xs_pos, hp.lam_pos, hp.kap_pos]
  have hk := hp.kap_pos; have hl := hp.lam_pos; have hx := hp.xs_pos
  have hN0 : (0 : ℝ) < N := by linarith
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hsN2 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN0.le
  set Q := sisRateMatrix N lam mu eps with hQdef
  have hQc := isRateMatrix_coupling hQ
  set M := A / √(N : ℝ) with hMdef
  have hM : 0 < M := by positivity
  have hsM : 0 < √M := Real.sqrt_pos.2 hM
  set G : Fin (N + 1) → ℝ := fun j => gfun N lam xs κ ((j : ℕ) : ℝ) with hG
  set c := cC lam mu eps J xs κ + 1 with hc
  have hK2 := cK2_pos hp
  have hc0 : 0 ≤ c := by rw [hc, cC]; positivity
  set m := min eps mu with hmdef
  have hm : 0 < m := lt_min hp.eps_pos hp.mu_pos
  set c0 := J / (κ + 2 * lam) ^ 2 with hc0def
  have hc0pos : 0 < c0 := by positivity
  set θ := m * N * ((c0 / N) ^ 2 / (6 * M)) / (4 * √M) with hθ
  set η := cK1 lam mu eps J κ / N / (2 * √M) with hη
  have hθ0 : 0 < θ := by positivity
  have hη0 : 0 < η := by have := cK1_pos hp; positivity
  set V : Fin (N + 1) × Fin (N + 1) → ℝ :=
    fun q => vfun N lam xs κ ((q.1 : ℕ) : ℝ) ((q.2 : ℕ) : ℝ) with hV
  set ind : Fin (N + 1) × Fin (N + 1) → ℝ :=
    fun q => if M < |G q.1 - G q.2| then 1 else 0 with hind
  have hgen : ∀ q, (coupling Q *ᵥ V) q ≤
      ((-θ) • (offDiag : Fin (N + 1) × Fin (N + 1) → ℝ) + (θ + η) • ind) q := by
    intro q
    have := coupled_drift hp hN hNk hM hM1 hM2 q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact this
  -- the averaging function `F ≥ |G|`
  set F : Fin (N + 1) → ℝ := fun z => N / (2 * √(N : ℝ)) * G z ^ 2 + 1 / (2 * √(N : ℝ))
    with hF
  have hF0 : ∀ z, 0 ≤ F z := fun z => by simp only [hF]; positivity
  have hGF : ∀ z, |G z| ≤ F z := by
    intro z
    simp only [hF]
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (√(N : ℝ) * |G z| - 1), sq_abs (G z)]
  have hPF : ∀ s, t₁ ≤ s → ∀ z, (ctmcTransition Q s *ᵥ F) z ≤ c / (2 * √(N : ℝ)) := by
    intro s hs z
    have hs0 : 0 ≤ s := ht₁.trans hs
    rw [hF, mulVec_affine hQ]
    have h1 := mulVec_g_sq_le hp hN hNk hQ hs0 z
    have h2 : Real.exp (-(2 * J) * s) ≤ 1 / N :=
      (Real.exp_le_exp.2 (by nlinarith)).trans he
    have h3 : gfun N lam xs κ ((z : ℕ) : ℝ) ^ 2 ≤ ((xs + 1) / κ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_gfun_le hp hN (Nat.cast_nonneg _)
        (fin_cast_le z)) 2
    have h4 : (ctmcTransition Q s *ᵥ fun j => G j ^ 2) z ≤ cC lam mu eps J xs κ / N := by
      have : Real.exp (-(2 * J) * s) * gfun N lam xs κ ((z : ℕ) : ℝ) ^ 2 ≤
          1 / N * ((xs + 1) / κ) ^ 2 :=
        mul_le_mul h2 h3 (sq_nonneg _) (by positivity)
      have e : cC lam mu eps J xs κ / N = 1 / N * ((xs + 1) / κ) ^ 2 +
          cK2 lam mu eps J xs κ / N / (2 * J) := by
        rw [cC]; field_simp
      rw [e]
      exact h1.trans (by linarith)
    calc N / (2 * √(N : ℝ)) * (ctmcTransition Q s *ᵥ fun j => G j ^ 2) z + 1 / (2 * √(N : ℝ))
        ≤ N / (2 * √(N : ℝ)) * (cC lam mu eps J xs κ / N) + 1 / (2 * √(N : ℝ)) := by
          gcongr
      _ = c / (2 * √(N : ℝ)) := by rw [hc]; field_simp
  -- the probability of a large gap
  have hind_le : ∀ q, ind q ≤ 1 / M * F q.1 + 1 / M * F q.2 + 0 := by
    intro q
    simp only [hind]
    split_ifs with h
    · rw [← mul_add, add_zero, div_mul_eq_mul_div, one_mul, le_div_iff₀ hM, one_mul]
      have := abs_sub (G q.1) (G q.2)
      linarith [hGF q.1, hGF q.2]
    · have := hF0 q.1; have := hF0 q.2
      positivity
  have hPind : ∀ s, t₁ ≤ s →
      (ctmcTransition (coupling Q) s *ᵥ ind) (x, y) ≤ c / A := by
    intro s hs
    have h1 := mulVec_le_mulVec hQc (ht₁.trans hs) hind_le (x, y)
    rw [coupling_mulVec_affine hQ] at h1
    have h2 := hPF s hs x
    have h3 := hPF s hs y
    have e : c / A = 1 / M * (c / (2 * √(N : ℝ))) + 1 / M * (c / (2 * √(N : ℝ))) + 0 := by
      rw [hMdef]; field_simp; ring
    rw [e]
    refine h1.trans ?_
    simp only
    gcongr
  -- the main differential inequality
  set p := (ctmcTransition (coupling Q) (t₁ + r) *ᵥ offDiag) (x, y) with hpdef
  have hk : ∀ s ∈ Set.Icc t₁ (t₁ + r),
      (ctmcTransition (coupling Q) s *ᵥ
          ((-θ) • (offDiag : Fin (N + 1) × Fin (N + 1) → ℝ) + (θ + η) • ind)) (x, y) ≤
        -θ * p + (θ + η) * (c / A) := by
    intro s hs
    rw [mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    have h1 := coupling_offDiag_antitone hQ (ht₁.trans hs.1) hs.2 (x, y)
    have h2 := hPind s hs.1
    nlinarith
  have hmain := mulVec_le_add_of_generator_le hQc hgen ht₁ (by linarith) (x, y) hk
  have hV0 : 0 ≤ (ctmcTransition (coupling Q) (t₁ + r) *ᵥ V) (x, y) :=
    mulVec_nonneg hQc (by linarith) (fun q => Real.sqrt_nonneg _) _
  have hVle : ∀ q, V q ≤ 1 / (2 * √M) * F q.1 + 1 / (2 * √M) * F q.2 + √M / 2 := by
    intro q
    simp only [hV, vfun]
    refine (sqrt_le_amgm (abs_nonneg _) hsM).trans ?_
    have h1 := abs_sub (G q.1) (G q.2)
    have h2 := hGF q.1
    have h3 := hGF q.2
    have : |gfun N lam xs κ ((q.1 : ℕ) : ℝ) - gfun N lam xs κ ((q.2 : ℕ) : ℝ)| / √M ≤
        (F q.1 + F q.2) / √M := by
      apply div_le_div_of_nonneg_right _ hsM.le
      simp only [hG] at h1 h2 h3
      linarith
    have e : 1 / (2 * √M) * F q.1 + 1 / (2 * √M) * F q.2 + √M / 2 =
        ((F q.1 + F q.2) / √M + √M) / 2 := by field_simp
    rw [e]
    linarith
  have hV1 : (ctmcTransition (coupling Q) t₁ *ᵥ V) (x, y) ≤
      c / (2 * √(N : ℝ) * √M) + √M / 2 := by
    have h1 := mulVec_le_mulVec hQc ht₁ hVle (x, y)
    rw [coupling_mulVec_affine hQ] at h1
    have h2 := hPF t₁ le_rfl x
    have h3 := hPF t₁ le_rfl y
    refine h1.trans ?_
    simp only
    have e : c / (2 * √(N : ℝ) * √M) + √M / 2 = 1 / (2 * √M) * (c / (2 * √(N : ℝ))) +
        1 / (2 * √M) * (c / (2 * √(N : ℝ))) + √M / 2 := by field_simp; ring
    rw [e]
    gcongr
  have hineq : θ * r * p ≤ c / (2 * √(N : ℝ) * √M) + √M / 2 + r * (θ + η) * c / A := by
    have e : (-θ * p + (θ + η) * (c / A)) * (t₁ + r - t₁) =
        -(θ * r * p) + r * (θ + η) * c / A := by ring
    rw [e] at hmain
    linarith
  have hηθ : η ≤ θ := by
    have hK1 := cK1_pos hp
    have hM2' : 12 * cK1 lam mu eps J κ * M ≤ m * c0 ^ 2 := hM2
    have e2 : θ = (m * c0 ^ 2 / (6 * M)) / (4 * √M * N) := by rw [hθ]; field_simp
    have e3 : η = (2 * cK1 lam mu eps J κ) / (4 * √M * N) := by rw [hη]; field_simp; ring
    rw [e2, e3]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hbound := ub_alg (N := (N : ℝ)) (M := M) (A := A) (sN := √(N : ℝ)) (sM := √M)
    hsN2.symm (Real.sq_sqrt hM.le).symm
    (by rw [Real.sq_sqrt hM.le, hMdef]; field_simp) hsN hsM hm hc0pos hr hc0 hηθ hineq
  refine (tvDist_le_coupling hQ (by linarith) x y).trans ?_
  rw [hc] at hbound
  have e : (12 * A * (cC lam mu eps J xs κ + 1 + A) / (m * c0 ^ 2 * r)) =
      12 * A * (cC lam mu eps J xs κ + 1 + A) /
        (min eps mu * (J / (κ + 2 * lam) ^ 2) ^ 2 * r) := rfl
  linarith

end Moments

/-! ### Assembly -/

private theorem worstTV_nonneg (N : ℕ) (lam mu eps t : ℝ) (π : Fin (N + 1) → ℝ) :
    0 ≤ worstTV N lam mu eps t π :=
  Real.iSup_nonneg fun _ => tvDist_nonneg' _ _

private theorem worstTV_le {N : ℕ} {lam mu eps t B : ℝ} {π : Fin (N + 1) → ℝ}
    (h : ∀ x, tvDist (fun y => ctmcTransition (sisRateMatrix N lam mu eps) t x y) π ≤ B) :
    worstTV N lam mu eps t π ≤ B :=
  ciSup_le h

private theorem le_worstTV (N : ℕ) (lam mu eps t : ℝ) (π : Fin (N + 1) → ℝ)
    (x : Fin (N + 1)) :
    tvDist (fun y => ctmcTransition (sisRateMatrix N lam mu eps) t x y) π ≤
      worstTV N lam mu eps t π :=
  le_ciSup (f := fun x => tvDist (fun y => ctmcTransition (sisRateMatrix N lam mu eps) t x y) π)
    (Set.finite_range _).bddAbove x

private theorem worstTV_le_one {N : ℕ} {lam mu eps t : ℝ} {π : Fin (N + 1) → ℝ}
    (hQ : IsRateMatrix (sisRateMatrix N lam mu eps)) (ht : 0 ≤ t) (hπ0 : ∀ x, 0 ≤ π x)
    (hπ1 : ∑ x, π x = 1) : worstTV N lam mu eps t π ≤ 1 :=
  worstTV_le fun x => tvDist_le_one (hQ.ctmcTransition_nonneg ht x) hπ0
    (hQ.sum_ctmcTransition t x) hπ1

private theorem exp_cutoffTime {lam mu eps : ℝ} (hJ : 0 < cutoffJ lam mu eps) {N : ℕ}
    (hN : 0 < (N : ℝ)) :
    Real.exp (-(2 * cutoffJ lam mu eps) * cutoffTime N lam mu eps) = 1 / N := by
  have e : -(2 * cutoffJ lam mu eps) * cutoffTime N lam mu eps = -Real.log N := by
    rw [cutoffTime]; field_simp
  rw [e, Real.exp_neg, Real.exp_log hN, one_div]

private theorem le_sqrt_of_sq_le {a N : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ N) : a ≤ √N := by
  calc a = √(a ^ 2) := (Real.sqrt_sq ha).symm
    _ ≤ √N := Real.sqrt_le_sqrt h

/-- **Cutoff for the logistic SIS epidemic with self-infection.** He, Luczak and Ross
(Theorem 1.2): with fixed `λ, μ, ε > 0`, the chains `(X_N)` have stationary laws `π_N` for
which they exhibit cutoff at `t_N = (1/2J) log N` with a window of constant size: for some
constant `w > 0`, `lim_{s→∞} liminf_N ρ_N(t_N - sw) = 1` and
`lim_{s→∞} limsup_N ρ_N(t_N + sw) = 0`.
(`hQ` records that each `sisRateMatrix` is a rate matrix, which holds since the rates are
nonnegative.)

Source: He, Luczak and Ross (2025), Theorem 1.2. -/
public theorem cutoff (lam mu eps : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (heps : 0 < eps)
    (hQ : ∀ N, IsRateMatrix (sisRateMatrix N lam mu eps)) :
    ∃ π : (N : ℕ) → Fin (N + 1) → ℝ,
      (∀ N x, 0 ≤ π N x) ∧
      (∀ N, ∑ x, π N x = 1) ∧
      (∀ N, (π N) ᵥ* sisRateMatrix N lam mu eps = 0) ∧
      ∃ w : ℝ, 0 < w ∧
        Tendsto (fun s : ℝ => liminf (fun N : ℕ =>
          worstTV N lam mu eps (cutoffTime N lam mu eps - s * w) (π N)) atTop) atTop (𝓝 1) ∧
        Tendsto (fun s : ℝ => limsup (fun N : ℕ =>
          worstTV N lam mu eps (cutoffTime N lam mu eps + s * w) (π N)) atTop) atTop (𝓝 0)
    := by
  have hp := prm_of hlam hmu heps
  set J := cutoffJ lam mu eps with hJdef
  set xs := (lam - mu - eps + J) / (2 * lam) with hxs
  set κ := (J - lam + mu + eps) / 2 with hκ
  have hJ : 0 < J := by rw [← hp.hJ]; nlinarith [hp.xs_pos, hp.kap_pos]
  have hk := hp.kap_pos
  have hx := hp.xs_pos
  have hK2 := cK2_pos hp
  have hK1 := cK1_pos hp
  have hNat : ∀ R : ℝ, ∀ᶠ N : ℕ in atTop, R ≤ (N : ℝ) := fun R =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop R
  refine ⟨fun N => statDist N lam mu eps, statDist_nonneg hlam hmu heps,
    statDist_sum hlam hmu heps, fun N => statDist_stationary hmu (hQ N), 1, one_pos, ?_, ?_⟩
  · -- the lower bound: `liminf_N ρ_N(t_N - s) ≥ 1 - L e^{-2 J s}`
    set L := 4 * cK2 lam mu eps J xs κ * κ ^ 2 / (J * xs ^ 2) with hL
    have hbound : ∀ s : ℝ, 0 ≤ s →
        1 - L * Real.exp (-(2 * J * s)) ≤ liminf (fun N : ℕ => worstTV N lam mu eps
            (cutoffTime N lam mu eps - s * 1) (statDist N lam mu eps)) atTop ∧
          liminf (fun N : ℕ => worstTV N lam mu eps
            (cutoffTime N lam mu eps - s * 1) (statDist N lam mu eps)) atTop ≤ 1 := by
      intro s hs
      have hev : ∀ᶠ N : ℕ in atTop, 1 ≤ (N : ℝ) ∧ 2 * lam ≤ (N : ℝ) * κ ∧
          0 ≤ cutoffTime N lam mu eps - s * 1 := by
        filter_upwards [hNat 1, hNat (2 * lam / κ), hNat (Real.exp (2 * J * s))] with N h1 h2 h3
        refine ⟨h1, by rwa [div_le_iff₀ hk] at h2, ?_⟩
        have hN0 : (0 : ℝ) < N := by linarith
        have hlog : 2 * J * s ≤ Real.log N := by
          rw [Real.le_log_iff_exp_le hN0]; exact h3
        rw [cutoffTime, mul_one, sub_nonneg, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      have hup : ∀ᶠ N : ℕ in atTop, worstTV N lam mu eps (cutoffTime N lam mu eps - s * 1)
          (statDist N lam mu eps) ≤ 1 := by
        filter_upwards [hev] with N hN
        exact worstTV_le_one (hQ N) hN.2.2 (statDist_nonneg hlam hmu heps N)
          (statDist_sum hlam hmu heps N)
      have hlow : ∀ᶠ N : ℕ in atTop, 1 - L * Real.exp (-(2 * J * s)) ≤
          worstTV N lam mu eps (cutoffTime N lam mu eps - s * 1) (statDist N lam mu eps) := by
        filter_upwards [hev] with N hN
        obtain ⟨h1, h2, h3⟩ := hN
        have hN0 : (0 : ℝ) < N := by linarith
        refine le_trans ?_ (le_worstTV N lam mu eps _ _ 0)
        refine le_trans (le_of_eq ?_) (lower_bound_N hp h1 h2 (hQ N)
          (statDist_nonneg hlam hmu heps N) (statDist_sum hlam hmu heps N)
          (statDist_stationary hmu (hQ N)) h3)
        have he := exp_cutoffTime (lam := lam) (mu := mu) (eps := eps) hJ hN0
        have e1 : (N : ℝ) * Real.exp (-J * (cutoffTime N lam mu eps - s * 1)) ^ 2 =
            Real.exp (2 * J * s) := by
          rw [← Real.exp_nat_mul]
          have : (((2 : ℕ) : ℝ) * (-J * (cutoffTime N lam mu eps - s * 1))) =
              -(2 * J) * cutoffTime N lam mu eps + 2 * J * s := by push_cast; ring
          rw [this, Real.exp_add, he]
          field_simp
        have e2 : J * N * (Real.exp (-J * (cutoffTime N lam mu eps - s * 1)) * (xs / κ)) ^ 2 =
            J * Real.exp (2 * J * s) * (xs / κ) ^ 2 := by
          rw [← e1]; ring
        rw [e2, hL, Real.exp_neg]
        field_simp
      refine ⟨le_liminf_of_le (isBoundedUnder_of_eventually_le hup).isCoboundedUnder_ge hlow,
        liminf_le_of_frequently_le hup.frequently
          (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun N =>
            worstTV_nonneg N lam mu eps _ _))⟩
    have hlim : Tendsto (fun s : ℝ => 1 - L * Real.exp (-(2 * J * s))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun s : ℝ => Real.exp (-(2 * J * s))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
      simpa using (h1.const_mul L).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with s hs using (hbound s hs).1
    · filter_upwards [eventually_ge_atTop 0] with s hs using (hbound s hs).2
  · -- the upper bound: `limsup_N ρ_N(t_N + s) ≤ C / s^{1/4}`
    set c := cC lam mu eps J xs κ + 1 with hc
    have hc0 : 0 ≤ c := by rw [hc, cC]; positivity
    set m := min eps mu with hmdef
    have hm : 0 < m := lt_min heps hmu
    set c0 := J / (κ + 2 * lam) ^ 2 with hc0def
    have hc0pos : 0 < c0 := by positivity
    set C' := 12 * (c + 1) / (m * c0 ^ 2) + 2 * c with hC'
    have hbound : ∀ s : ℝ, 1 ≤ s →
        0 ≤ limsup (fun N : ℕ => worstTV N lam mu eps
            (cutoffTime N lam mu eps + s * 1) (statDist N lam mu eps)) atTop ∧
          limsup (fun N : ℕ => worstTV N lam mu eps
            (cutoffTime N lam mu eps + s * 1) (statDist N lam mu eps)) atTop ≤ C' / √(√s) := by
      intro s hs
      set A := √(√s) with hA
      have hs0 : 0 ≤ s := by linarith
      have hA1 : 1 ≤ A := Real.one_le_sqrt.2 (Real.one_le_sqrt.2 hs)
      have hA2 : A ^ 2 = √s := Real.sq_sqrt (Real.sqrt_nonneg s)
      have hA4 : A ^ 2 * A ^ 2 = s := by rw [hA2]; exact Real.mul_self_sqrt hs0
      have hev : ∀ᶠ N : ℕ in atTop, worstTV N lam mu eps (cutoffTime N lam mu eps + s * 1)
          (statDist N lam mu eps) ≤ 12 * A * (c + A) / (m * c0 ^ 2 * s) + 2 * c / A := by
        filter_upwards [hNat 1, hNat (2 * lam / κ), hNat ((4 * J / κ ^ 2) ^ 2),
          hNat ((12 * cK1 lam mu eps J κ * A / (m * c0 ^ 2)) ^ 2)] with N h1 h2 h3 h4
        have hN0 : (0 : ℝ) < N := by linarith
        have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
        have hsNN : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hN0.le
        have hNk : 2 * lam ≤ (N : ℝ) * κ := by rwa [div_le_iff₀ hk] at h2
        have h3' := le_sqrt_of_sq_le (by positivity) h3
        have h4' := le_sqrt_of_sq_le (by positivity) h4
        have hM1 : 4 * J / κ ^ 2 / N ≤ A / √(N : ℝ) := by
          rw [div_le_div_iff₀ hN0 hsN]
          calc 4 * J / κ ^ 2 * √(N : ℝ) ≤ √(N : ℝ) * √(N : ℝ) :=
                mul_le_mul_of_nonneg_right h3' hsN.le
            _ = N := hsNN
            _ ≤ A * N := by nlinarith
        have hM2 : 12 * cK1 lam mu eps J κ * (A / √(N : ℝ)) ≤ m * c0 ^ 2 := by
          rw [div_le_iff₀ (by positivity)] at h4'
          rw [mul_div_assoc', div_le_iff₀ hsN]
          linarith
        have ht₁ : 0 ≤ cutoffTime N lam mu eps := by
          rw [cutoffTime]
          have := Real.log_nonneg h1
          positivity
        have he := (exp_cutoffTime (lam := lam) (mu := mu) (eps := eps) hJ hN0).le
        apply worstTV_le
        intro x
        have hstat := vecMul_ctmcTransition (statDist_stationary hmu (hQ N))
          (cutoffTime N lam mu eps + s * 1)
        have hπ : statDist N lam mu eps = fun z => ∑ y, statDist N lam mu eps y *
            ctmcTransition (sisRateMatrix N lam mu eps) (cutoffTime N lam mu eps + s * 1) y z := by
          conv_lhs => rw [← hstat]
          rfl
        rw [hπ]
        refine (tvDist_mix_le _ (statDist_nonneg hlam hmu heps N)
          (statDist_sum hlam hmu heps N)).trans ?_
        calc ∑ y, statDist N lam mu eps y * tvDist (fun z => ctmcTransition
              (sisRateMatrix N lam mu eps) (cutoffTime N lam mu eps + s * 1) x z)
              (fun z => ctmcTransition (sisRateMatrix N lam mu eps)
                (cutoffTime N lam mu eps + s * 1) y z)
            ≤ ∑ y, statDist N lam mu eps y * (12 * A * (c + A) / (m * c0 ^ 2 * s) +
                2 * c / A) := by
              refine Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left ?_ (statDist_nonneg hlam hmu heps N y)
              rw [mul_one]
              exact upper_bound_N hp h1 hNk (hQ N) hA1 (by linarith) ht₁ he hM1 hM2 x y
          _ = 12 * A * (c + A) / (m * c0 ^ 2 * s) + 2 * c / A := by
              rw [← Finset.sum_mul, statDist_sum hlam hmu heps N, one_mul]
      have hB : 12 * A * (c + A) / (m * c0 ^ 2 * s) + 2 * c / A ≤ C' / A := by
        have hA0 : 0 < A := by linarith
        have e1 : 12 * A * (c + A) / (m * c0 ^ 2 * s) =
            12 * (c + A) / (m * c0 ^ 2 * A ^ 3) := by
          rw [← hA4]; field_simp
        have e2 : 12 * (c + A) / (m * c0 ^ 2 * A ^ 3) ≤ 12 * (c + 1) / (m * c0 ^ 2) / A := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hA3 : A ≤ A ^ 3 := by nlinarith
          have hA23 : A ^ 2 ≤ A ^ 3 := by nlinarith
          have hcA := mul_le_mul_of_nonneg_left hA3 hc0
          have : (c + A) * A ≤ (c + 1) * A ^ 3 := by nlinarith
          have hmc : 0 ≤ 12 * (m * c0 ^ 2) := by positivity
          have := mul_le_mul_of_nonneg_left this hmc
          nlinarith
        rw [e1, hC', add_div]
        linarith
      refine ⟨le_limsup_of_frequently_le (Eventually.of_forall fun N =>
          worstTV_nonneg N lam mu eps _ _).frequently (isBoundedUnder_of_eventually_le hev),
        limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun N =>
          worstTV_nonneg N lam mu eps _ _) (hev.mono fun N hN => hN.trans hB)⟩
    have hlim : Tendsto (fun s : ℝ => C' / √(√s)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with s hs using (hbound s hs).1
    · filter_upwards [eventually_ge_atTop 1] with s hs using (hbound s hs).2

end WantedExt.Biology.Epidemiology.SISLogisticCutoffWanted
