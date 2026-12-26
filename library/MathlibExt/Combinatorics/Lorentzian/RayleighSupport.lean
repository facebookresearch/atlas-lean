/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Lorentzian.Defs
public import MathlibExt.Combinatorics.Matroid.MConvex

/-!
# Supports of `c`-Rayleigh polynomials

We prove that the support of a homogeneous `c`-Rayleigh polynomial is M-convex (Brändén and Huh,
*Lorentzian polynomials*, Ann. of Math. 192 (2020), Theorem 2.23). Throughout, `c`-Rayleigh means
`IsRayleigh c`, the directional form of the property defined in
`MathlibExt.Combinatorics.Lorentzian.Defs`: it bounds iterated directional derivatives in all
nonnegative directions, not only the partial derivatives `∂^α`, so it is stronger than and
implies the paper's Definition 2.18.

## Main results

* `IsRayleigh.pderiv`, `IsRayleigh.rename`: contraction and identification of variables preserve
  the `c`-Rayleigh property (Lemma 2.20 (1) and (3));
* `IsRayleigh.exists_add_single_mem_lowerSupport`: the augmentation property of the lower support
  `{δ | δ ≤ γ for some γ ∈ supp f}` of a `c`-Rayleigh polynomial `f` (Lemma 2.22 (2) for the
  translate `f (w + 𝟙)`, whose support is the lower support of `f`);
* `isMConvex_support_of_isRayleigh`: Theorem 2.23.

## Implementation notes

We never form the translate `f (w + 𝟙)`: its support is the lower support of `f`, which is
downward closed by construction, so the interval convexity of Lemma 2.22 (1) is not needed. In
the paper's minimal counterexample for Lemma 2.22 (2), the contraction to disjoint supports
becomes the iterated derivative `∂^(α ⊓ β)`, the identification of the variables in the support
of `β` is `MvPolynomial.rename`, and the analytic contradiction evaluates the Rayleigh inequality
for `∂ₙ` at the points `𝟙 + s e_j`, `s → ∞`. Theorem 2.23 then follows from the augmentation
property applied to `α - e_i` and `β`, as in the proof of Lemma 2.21.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Lorentzian

open MvPolynomial Finsupp
open MathlibExt.Combinatorics.Matroid.MConvex

variable {σ : Type*} [Fintype σ] {c : ℝ}

/-! ### Directional derivatives -/

private theorem dirDeriv_single [DecidableEq σ] (i : σ) (f : MvPolynomial σ ℝ) :
    dirDeriv (Pi.single i 1) f = pderiv i f := by
  simp [dirDeriv, Pi.single_apply]

private theorem dirDeriv_add (u : σ → ℝ) (p q : MvPolynomial σ ℝ) :
    dirDeriv u (p + q) = dirDeriv u p + dirDeriv u q := by
  simp [dirDeriv, Finset.sum_add_distrib, smul_add]

private theorem dirDeriv_C (u : σ → ℝ) (a : ℝ) : dirDeriv u (C a) = 0 := by
  simp [dirDeriv]

private theorem dirDeriv_mul_X (u : σ → ℝ) (p : MvPolynomial σ ℝ) (k : σ) :
    dirDeriv u (p * X k) = dirDeriv u p * X k + u k • p := by
  classical
  simp only [dirDeriv, Derivation.leibniz, pderiv_X, Pi.single_apply, smul_add,
    Finset.sum_add_distrib, Finset.sum_mul, smul_eq_mul]
  simp [mul_comm, add_comm]

private theorem eval_dirDeriv_dirDeriv (u v w : σ → ℝ) (f : MvPolynomial σ ℝ) :
    eval w (dirDeriv u (dirDeriv v f)) =
      ∑ i, ∑ j, u i * v j * eval w (pderiv i (pderiv j f)) := by
  simp [dirDeriv, smul_eval, Finset.mul_sum, mul_assoc]

/-- Directional derivatives commute with renaming the variables. -/
private theorem dirDeriv_rename (ρ : σ → σ) (u : σ → ℝ) (p : MvPolynomial σ ℝ) :
    dirDeriv u (rename ρ p) = rename ρ (dirDeriv (u ∘ ρ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dirDeriv_C]
  | add p q hp hq => simp [dirDeriv_add, hp, hq]
  | mul_X p k hp => simp [dirDeriv_mul_X, hp]

private theorem foldr_dirDeriv_rename (ρ : σ → σ) (us : List (σ → ℝ)) (f : MvPolynomial σ ℝ) :
    us.foldr dirDeriv (rename ρ f) = rename ρ ((us.map (· ∘ ρ)).foldr dirDeriv f) := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [ih, dirDeriv_rename]

/-! ### Closure properties of `c`-Rayleigh polynomials -/

/-- The `c`-Rayleigh inequality extends bilinearly from pairs of coordinate directions to pairs
of nonnegative directions. -/
private theorem IsRayleigh.eval_mul_dirDeriv_dirDeriv_le {f : MvPolynomial σ ℝ}
    (hf : IsRayleigh c f) {us : List (σ → ℝ)} (hus : ∀ u ∈ us, 0 ≤ u) {u v w : σ → ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    eval w (us.foldr dirDeriv f) * eval w (dirDeriv u (dirDeriv v (us.foldr dirDeriv f))) ≤
      c * (eval w (dirDeriv u (us.foldr dirDeriv f)) *
        eval w (dirDeriv v (us.foldr dirDeriv f))) := by
  set g := us.foldr dirDeriv f
  rw [eval_dirDeriv_dirDeriv, eval_dirDeriv, eval_dirDeriv, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h := hf.2 us hus i j w hw
  have huv : 0 ≤ u i * v j := mul_nonneg (hu i) (hv j)
  calc eval w g * (u i * v j * eval w (pderiv i (pderiv j g)))
      = (u i * v j) * (eval w g * eval w (pderiv i (pderiv j g))) := by ring
    _ ≤ (u i * v j) * (c * (eval w (pderiv i g) * eval w (pderiv j g))) :=
      mul_le_mul_of_nonneg_left h huv
    _ = c * (u i * eval w (pderiv i g) * (v j * eval w (pderiv j g))) := by ring

/-- **Contraction** (Brändén and Huh, Lemma 2.20 (1), for the directional form of the
`c`-Rayleigh property of `IsRayleigh`, which implies Definition 2.18): partial derivatives of
`c`-Rayleigh polynomials are `c`-Rayleigh. -/
theorem IsRayleigh.pderiv {f : MvPolynomial σ ℝ} (hf : IsRayleigh c f) (i : σ) :
    IsRayleigh c (pderiv i f) := by
  classical
  refine ⟨fun m => ?_, fun us hus k l w hw => ?_⟩
  · rw [coeff_pderiv]
    exact mul_nonneg (hf.1 _) (by positivity)
  · have hus' : ∀ u ∈ us ++ [Pi.single i 1], 0 ≤ u := by
      intro u hu
      rcases List.mem_append.1 hu with h | h
      · exact hus u h
      · rw [List.mem_singleton.1 h]
        exact Pi.single_nonneg.2 zero_le_one
    have h := hf.2 _ hus' k l w hw
    simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil, dirDeriv_single] using h

omit [Fintype σ] in
private theorem coeff_rename_eq_sum [DecidableEq σ] (ρ : σ → σ) (p : MvPolynomial σ ℝ)
    (m : σ →₀ ℕ) :
    (rename ρ p).coeff m = ∑ a ∈ p.support, if a.mapDomain ρ = m then p.coeff a else 0 := by
  classical
  nth_rewrite 1 [p.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [rename_monomial, MvPolynomial.coeff_monomial, eq_comm]

omit [Fintype σ] in
private theorem mem_support_rename_mapDomain {p : MvPolynomial σ ℝ} (hp : ∀ m, 0 ≤ p.coeff m)
    (ρ : σ → σ) {a : σ →₀ ℕ} (ha : a ∈ p.support) :
    a.mapDomain ρ ∈ (rename ρ p).support := by
  classical
  rw [MvPolynomial.mem_support_iff, coeff_rename_eq_sum]
  have ha' := lt_of_le_of_ne (hp a) (Ne.symm (MvPolynomial.mem_support_iff.1 ha))
  refine ne_of_gt (lt_of_lt_of_le ha' ?_)
  have := Finset.single_le_sum
    (f := fun b => if b.mapDomain ρ = a.mapDomain ρ then p.coeff b else 0)
    (fun b _ => by split_ifs <;> simp [hp b]) ha
  simpa using this

/-- **Identification of variables** (Brändén and Huh, Lemma 2.20 (3), for the directional form of
the `c`-Rayleigh property of `IsRayleigh`, which implies Definition 2.18): renaming the variables
of a `c`-Rayleigh polynomial along any map `σ → σ` gives a `c`-Rayleigh polynomial. -/
theorem IsRayleigh.rename {f : MvPolynomial σ ℝ} (hf : IsRayleigh c f)
    (ρ : σ → σ) : IsRayleigh c (rename ρ f) := by
  classical
  refine ⟨fun m => ?_, fun us hus i j w hw => ?_⟩
  · rw [coeff_rename_eq_sum]
    exact Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hf.1 a]
  · have hus' : ∀ u ∈ us.map (· ∘ ρ), 0 ≤ u := by
      intro u hu
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      exact fun x => hus a ha (ρ x)
    have hs : ∀ k : σ, 0 ≤ (Pi.single k (1 : ℝ) : σ → ℝ) ∘ ρ :=
      fun k x => (Pi.single_nonneg.2 zero_le_one : (0 : σ → ℝ) ≤ Pi.single k 1) (ρ x)
    have h := hf.eval_mul_dirDeriv_dirDeriv_le hus' (hs i) (hs j) (w := w ∘ ρ) (fun x => hw (ρ x))
    simpa only [foldr_dirDeriv_rename, ← dirDeriv_single, dirDeriv_rename, eval_rename] using h

/-! ### Lower supports -/

/-- The exponents lying below some exponent in the support of `f`. For `f` with nonnegative
coefficients this is the support of the translate `f (w + 𝟙)`. -/
def lowerSupport (f : MvPolynomial σ ℝ) : Set (σ →₀ ℕ) := {δ | ∃ γ ∈ f.support, δ ≤ γ}

omit [Fintype σ] in
private theorem mem_lowerSupport_of_le {f : MvPolynomial σ ℝ} {δ δ' : σ →₀ ℕ} (h : δ ≤ δ')
    (h' : δ' ∈ lowerSupport f) : δ ∈ lowerSupport f := by
  obtain ⟨γ, hγ, hle⟩ := h'
  exact ⟨γ, hγ, h.trans hle⟩

omit [Fintype σ] in
private theorem mem_lowerSupport_of_mem {f : MvPolynomial σ ℝ} {γ : σ →₀ ℕ} (h : γ ∈ f.support) :
    γ ∈ lowerSupport f :=
  ⟨γ, h, le_rfl⟩

omit [Fintype σ] in
private theorem mem_support_pderiv {f : MvPolynomial σ ℝ} {i : σ} {γ : σ →₀ ℕ} :
    γ ∈ (pderiv i f).support ↔ γ + single i 1 ∈ f.support := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_pderiv]
  have : ((γ i : ℝ) + 1) ≠ 0 := by positivity
  simp [this]

omit [Fintype σ] in
private theorem mem_lowerSupport_pderiv {f : MvPolynomial σ ℝ} {i : σ} {δ : σ →₀ ℕ} :
    δ ∈ lowerSupport (pderiv i f) ↔ δ + single i 1 ∈ lowerSupport f := by
  constructor
  · rintro ⟨γ, hγ, hle⟩
    exact ⟨γ + single i 1, mem_support_pderiv.1 hγ, (add_le_add_iff_right _).2 hle⟩
  · rintro ⟨γ, hγ, hle⟩
    have hi : single i 1 ≤ γ := le_trans le_add_self hle
    exact ⟨γ - single i 1, mem_support_pderiv.2 (by rwa [tsub_add_cancel_of_le hi]),
      le_tsub_of_add_le_right hle⟩

/-- Iterated contraction: for every exponent `μ` there is a `c`-Rayleigh polynomial (namely
`∂^μ f`) whose lower support is the lower support of `f` shifted by `-μ`. -/
private theorem IsRayleigh.exists_lowerSupport_shift (μ : σ →₀ ℕ) :
    ∀ {f : MvPolynomial σ ℝ}, IsRayleigh c f → ∃ g : MvPolynomial σ ℝ, IsRayleigh c g ∧
      ∀ δ, δ ∈ lowerSupport g ↔ δ + μ ∈ lowerSupport f := by
  induction μ using Finsupp.induction_linear with
  | zero => exact fun {f} hf => ⟨f, hf, fun δ => by simp⟩
  | add μ ν hμ hν =>
    intro f hf
    obtain ⟨g, hg, hg'⟩ := hμ hf
    obtain ⟨h, hh, hh'⟩ := hν hg
    exact ⟨h, hh, fun δ => by rw [hh', hg', add_assoc, add_comm ν μ]⟩
  | single i b =>
    induction b with
    | zero => exact fun {f} hf => ⟨f, hf, fun δ => by simp⟩
    | succ b ih =>
      intro f hf
      obtain ⟨g, hg, hg'⟩ := ih hf
      refine ⟨_root_.MvPolynomial.pderiv i g, hg.pderiv i, fun δ => ?_⟩
      rw [mem_lowerSupport_pderiv, hg', add_assoc, ← single_add, add_comm 1 b]

/-! ### Evaluations of polynomials with nonnegative coefficients -/

private theorem coeff_mul_prod_le_eval {p : MvPolynomial σ ℝ} (hp : ∀ m, 0 ≤ p.coeff m)
    {w : σ → ℝ} (hw : 0 ≤ w) (γ : σ →₀ ℕ) : p.coeff γ * ∏ i, w i ^ γ i ≤ eval w p := by
  have hnn : ∀ d ∈ p.support, 0 ≤ p.coeff d * ∏ i, w i ^ d i :=
    fun d _ => mul_nonneg (hp d) (Finset.prod_nonneg fun i _ => pow_nonneg (hw i) _)
  rw [eval_eq']
  by_cases hγ : γ ∈ p.support
  · exact Finset.single_le_sum hnn hγ
  · rw [MvPolynomial.notMem_support_iff.1 hγ, zero_mul]
    exact Finset.sum_nonneg hnn

omit [Fintype σ] in
private theorem eval_eq_of_forall_mem_support {p : MvPolynomial σ ℝ} {j : σ}
    (hp : ∀ m ∈ p.support, m j = 0) {w w' : σ → ℝ} (h : ∀ k, k ≠ j → w k = w' k) :
    eval w p = eval w' p := by
  rw [eval_eq, eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k = j
  · subst hk
    simp [hp m hm]
  · rw [h k hk]

/-! ### The augmentation property of lower supports -/

/-- The analytic step of Brändén and Huh, Lemma 2.22 (2): a `c`-Rayleigh polynomial cannot have
`e_j` and `2 e_n` in its lower support while missing `e_j + e_n`. Along `w = 𝟙 + s e_j`, the
quantities `∂ₙ f (w)` and `∂ₙ² f (w)` do not depend on `s`, while `f (w)` grows at least
linearly in `s`. -/
private theorem false_of_mixed {f : MvPolynomial σ ℝ} (hf : IsRayleigh c f)
    {j n : σ} (hjn : j ≠ n) (hj : single j 1 ∈ lowerSupport f)
    (hn : single n 2 ∈ lowerSupport f) (hjn' : single j 1 + single n 1 ∉ lowerSupport f) :
    False := by
  classical
  have h1 : ∀ m ∈ (pderiv n f).support, m j = 0 := by
    intro m hm
    by_contra hmj
    refine hjn' ⟨m + single n 1, mem_support_pderiv.1 hm, fun k => ?_⟩
    by_cases hkj : k = j
    · subst hkj
      simp [hjn]
      omega
    · by_cases hkn : k = n
      · subst hkn
        simp [hjn]
      · simp [Ne.symm hkj, Ne.symm hkn]
  have h2 : ∀ m ∈ (pderiv n (pderiv n f)).support, m j = 0 := by
    intro m hm
    have := h1 _ (mem_support_pderiv.1 hm)
    simpa [single_apply, Ne.symm hjn] using this
  let w : ℝ → σ → ℝ := fun s k => if k = j then 1 + s else 1
  have hw : ∀ s, 0 ≤ s → 0 ≤ w s := fun s hs k => by
    simp only [w, Pi.zero_apply]
    split_ifs <;> linarith
  have hw1 : ∀ s, ∀ k, k ≠ j → w s k = (1 : σ → ℝ) k := fun s k hk => by simp [w, hk]
  have hK : ∀ s, eval (w s) (pderiv n f) = eval 1 (pderiv n f) :=
    fun s => eval_eq_of_forall_mem_support h1 (hw1 s)
  have hB : ∀ s, eval (w s) (pderiv n (pderiv n f)) = eval 1 (pderiv n (pderiv n f)) :=
    fun s => eval_eq_of_forall_mem_support h2 (hw1 s)
  set K := eval 1 (pderiv n f)
  set B := eval 1 (pderiv n (pderiv n f))
  have hf2 := (hf.pderiv n).pderiv n
  have hBpos : 0 < B := by
    obtain ⟨γ, hγ, hγle⟩ := hn
    have h22 : (single n 2 : σ →₀ ℕ) = single n 1 + single n 1 := by rw [← single_add]
    have hmem : γ - single n 2 ∈ (pderiv n (pderiv n f)).support := by
      rw [mem_support_pderiv, mem_support_pderiv, add_assoc, ← h22, tsub_add_cancel_of_le hγle]
      exact hγ
    have hle := coeff_mul_prod_le_eval hf2.1 (w := 1) (fun _ => zero_le_one) (γ - single n 2)
    have hpos : 0 < (pderiv n (pderiv n f)).coeff (γ - single n 2) :=
      lt_of_le_of_ne (hf2.1 _) (Ne.symm (MvPolynomial.mem_support_iff.1 hmem))
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at hle
    linarith
  obtain ⟨γ₁, hγ₁, hγ₁le⟩ := hj
  set a := f.coeff γ₁
  have ha : 0 < a := lt_of_le_of_ne (hf.1 _) (Ne.symm (MvPolynomial.mem_support_iff.1 hγ₁))
  have hj1 : 1 ≤ γ₁ j := single_le_iff.1 hγ₁le
  have hlow : ∀ s, 0 ≤ s → a * (1 + s) ≤ eval (w s) f := by
    intro s hs
    refine le_trans ?_ (coeff_mul_prod_le_eval hf.1 (hw s hs) γ₁)
    have hprod : ∏ i, w s i ^ γ₁ i = (1 + s) ^ γ₁ j := by
      rw [Finset.prod_eq_single j]
      · simp [w]
      · intro b _ hb
        simp [w, hb]
      · simp
    rw [hprod]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by omega)) ha.le
  have hab : 0 < a * B := mul_pos ha hBpos
  have key : ∀ s, 0 ≤ s → a * (1 + s) * B ≤ c * (K * K) := by
    intro s hs
    have h := hf.2 [] (by simp) n n (w s) (hw s hs)
    simp only [List.foldr_nil, hK, hB] at h
    exact le_trans (mul_le_mul_of_nonneg_right (hlow s hs) hBpos.le) h
  have hcK : c * (K * K) ≤ |c| * (K * K) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (mul_self_nonneg K)
  have hs := key (|c| * (K * K) / (a * B))
    (div_nonneg (mul_nonneg (abs_nonneg c) (mul_self_nonneg K)) hab.le)
  have heq : a * (1 + |c| * (K * K) / (a * B)) * B = a * B + |c| * (K * K) := by
    field_simp
  linarith

/-- The combinatorial core of Brändén and Huh, Lemma 2.22 (2), after identifying the variables
in the support of `β`: the lower support of a `c`-Rayleigh polynomial cannot contain `d e_n`
and an `α` of smaller degree with `α + e_n` missing. -/
private theorem false_of_single {f : MvPolynomial σ ℝ} (hf : IsRayleigh c f)
    {n : σ} {d : ℕ} {α : σ →₀ ℕ} (hβ : single n d ∈ lowerSupport f)
    (hα : α ∈ lowerSupport f) (hlt : degree α < d)
    (hfail : α + single n 1 ∉ lowerSupport f) : False := by
  classical
  set S := lowerSupport f
  let T : (σ →₀ ℕ) → Prop := fun γ => γ ∈ S ∧ degree γ < d ∧ γ + single n 1 ∉ S
  have hT : ∀ γ, T γ → γ n < d := fun γ hγ => lt_of_le_of_lt (le_degree n γ) hγ.2.1
  let P : ℕ → Prop := fun m => ∃ γ, T γ ∧ γ n = m
  have hαT : T α := ⟨hα, hlt, hfail⟩
  set m := Nat.findGreatest P d
  have hm : P m := Nat.findGreatest_spec (hT α hαT).le ⟨α, hαT, rfl⟩
  have hmax : ∀ γ, T γ → γ n ≤ m := fun γ hγ => Nat.le_findGreatest (hT γ hγ).le ⟨γ, hγ, rfl⟩
  have hQ : ∃ k, ∃ γ, T γ ∧ γ n = m ∧ degree γ = k := by
    obtain ⟨γ, hγ, h⟩ := hm
    exact ⟨_, γ, hγ, h, rfl⟩
  obtain ⟨γ, hγT, hγn, hγk⟩ := Nat.find_spec hQ
  have hmin : ∀ γ', T γ' → γ' n = m → degree γ ≤ degree γ' := fun γ' h1 h2 =>
    hγk ▸ Nat.find_min' hQ ⟨γ', h1, h2, rfl⟩
  obtain ⟨j, hjn, hj⟩ : ∃ j, j ≠ n ∧ γ j ≠ 0 := by
    by_contra h
    push Not at h
    have hγs : γ = single n (γ n) := by
      ext l
      by_cases hl : l = n
      · subst hl
        simp
      · simp [h l hl, Ne.symm hl]
    have hdeg : degree γ = γ n := by rw [hγs, degree_single, single_eq_same]
    refine hγT.2.2 (mem_lowerSupport_of_le (fun l => ?_) hβ)
    by_cases hl : l = n
    · subst hl
      have := hγT.2.1
      simp
      omega
    · simp [h l hl, Ne.symm hl]
  set γ' := γ - single j 1
  have hjle : single j 1 ≤ γ := single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj)
  have hγ'eq : γ' + single j 1 = γ := tsub_add_cancel_of_le hjle
  have hγ'S : γ' ∈ S := mem_lowerSupport_of_le tsub_le_self hγT.1
  have hγ'n : γ' n = m := by simp [γ', hjn, hγn]
  have hγ'deg : degree γ' + 1 = degree γ := by rw [← hγ'eq, map_add, degree_single]
  have hd := hγT.2.1
  have h1 : γ' + single n 1 ∈ S := by
    by_contra h
    have := hmin γ' ⟨hγ'S, by omega, h⟩ hγ'n
    omega
  have h2 : γ' + single n 1 + single n 1 ∈ S := by
    by_contra h
    have := hmax _ ⟨h1, by rw [map_add, degree_single]; omega, h⟩
    simp [hγ'n] at this
  obtain ⟨g, hg, hg'⟩ := hf.exists_lowerSupport_shift γ'
  refine false_of_mixed hg hjn ?_ ?_ ?_
  · rw [hg', add_comm, hγ'eq]
    exact hγT.1
  · rw [hg', show (single n 2 : σ →₀ ℕ) = single n 1 + single n 1 by rw [← single_add],
      add_comm, ← add_assoc]
    exact h2
  · rw [hg']
    intro h
    apply hγT.2.2
    have heq : γ + single n 1 = single j 1 + single n 1 + γ' := by
      rw [← hγ'eq]
      abel
    rwa [heq]

private theorem mapDomain_apply_eq_sum [DecidableEq σ] (ρ : σ → σ) (γ : σ →₀ ℕ) (l : σ) :
    γ.mapDomain ρ l = ∑ k, if ρ k = l then γ k else 0 := by
  rw [mapDomain, sum_fintype _ _ (by simp)]
  simp [single_apply, eq_comm]

/-- Brändén and Huh, Lemma 2.22 (2), in the case where `α` and `β` have disjoint supports: the
variables in the support of `β` are identified with a single variable `n`. -/
private theorem false_of_disjoint {f : MvPolynomial σ ℝ} (hf : IsRayleigh c f)
    {α β : σ →₀ ℕ} (hα : α ∈ lowerSupport f) (hβ : β ∈ lowerSupport f)
    (hlt : degree α < degree β) (hdisj : ∀ k, β k ≠ 0 → α k = 0)
    (hfail : ∀ k, β k ≠ 0 → α + single k 1 ∉ lowerSupport f) : False := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, β n ≠ 0 := by
    by_contra h
    push Not at h
    have : β = 0 := by
      ext k
      simp [h k]
    rw [this, map_zero] at hlt
    omega
  let ρ : σ → σ := fun k => if β k ≠ 0 then n else k
  have hρN : ∀ γ : σ →₀ ℕ, γ.mapDomain ρ n = ∑ k ∈ β.support, γ k := by
    intro γ
    rw [mapDomain_apply_eq_sum, ← Finset.univ_inter β.support, ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ρ k = n ↔ k ∈ β.support := by
      simp only [ρ, Finsupp.mem_support_iff]
      split_ifs with hk
      · simp [hk]
      · simp only [hk, iff_false]
        rintro rfl
        exact hk hn
    simp only [this]
  have hρoff : ∀ γ : σ →₀ ℕ, ∀ l, β l = 0 → γ.mapDomain ρ l = γ l := by
    intro γ l hl
    rw [mapDomain_apply_eq_sum, Finset.sum_eq_single l]
    · simp [ρ, hl]
    · intro k _ hkl
      have : ρ k ≠ l := by
        simp only [ρ]
        split_ifs with hk
        · rintro rfl
          exact hn hl
        · exact hkl
      simp [this]
    · simp
  have hF2 := hf.rename ρ
  have ha : single n (degree β) ∈ lowerSupport (rename ρ f) := by
    obtain ⟨γ, hγ, hle⟩ := hβ
    refine ⟨γ.mapDomain ρ, mem_support_rename_mapDomain hf.1 ρ hγ, ?_⟩
    rw [single_le_iff, hρN]
    exact Finset.sum_le_sum fun k _ => hle k
  have hb : α ∈ lowerSupport (rename ρ f) := by
    obtain ⟨γ, hγ, hle⟩ := hα
    refine ⟨γ.mapDomain ρ, mem_support_rename_mapDomain hf.1 ρ hγ, fun l => ?_⟩
    by_cases hl : β l = 0
    · rw [hρoff γ l hl]
      exact hle l
    · rw [hdisj l hl]
      exact Nat.zero_le _
  have hc : α + single n 1 ∉ lowerSupport (rename ρ f) := by
    rintro ⟨δ, hδ, hle⟩
    obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero ρ f δ (MvPolynomial.mem_support_iff.1 hδ)
    have h1 : 1 ≤ ∑ k ∈ β.support, u k := by
      have := hle n
      rw [hρN] at this
      simpa [hdisj n hn] using this
    obtain ⟨k, hk, hku⟩ : ∃ k ∈ β.support, u k ≠ 0 := by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero h] at h1
      omega
    have hk' : β k ≠ 0 := Finsupp.mem_support_iff.1 hk
    refine hfail k hk' ⟨u, MvPolynomial.mem_support_iff.2 hu, fun l => ?_⟩
    by_cases hl : β l = 0
    · have := hle l
      rw [hρoff u l hl] at this
      have hkl : k ≠ l := by
        rintro rfl
        exact hk' hl
      have hnl : n ≠ l := by
        rintro rfl
        exact hn hl
      simpa [single_apply, hnl, hkl] using this
    · rw [Finsupp.add_apply, hdisj l hl, zero_add, single_apply]
      split_ifs with hkl
      · subst hkl
        omega
      · exact Nat.zero_le _
  exact false_of_single hF2 ha hb hlt hc

/-- **Augmentation property of lower supports** (Brändén and Huh, *Lorentzian polynomials*,
Ann. of Math. 192 (2020), Lemma 2.22 (2), applied to the translate `f (w + 𝟙)` whose support is
the lower support of `f`). If `f` is `c`-Rayleigh and `α, β` lie in the lower support of `f`
with `|α| < |β|`, then `α + e_k` lies in the lower support for some `k` with `α_k < β_k`. -/
theorem IsRayleigh.exists_add_single_mem_lowerSupport {f : MvPolynomial σ ℝ}
    (hf : IsRayleigh c f) {α β : σ →₀ ℕ} (hα : α ∈ lowerSupport f)
    (hβ : β ∈ lowerSupport f) (hlt : degree α < degree β) :
    ∃ k, α k < β k ∧ α + single k 1 ∈ lowerSupport f := by
  by_contra hfail
  push Not at hfail
  set μ := α ⊓ β
  obtain ⟨g, hg, hg'⟩ := hf.exists_lowerSupport_shift μ
  have hαμ : α - μ + μ = α := tsub_add_cancel_of_le inf_le_left
  have hβμ : β - μ + μ = β := tsub_add_cancel_of_le inf_le_right
  refine false_of_disjoint hg (α := α - μ) (β := β - μ) ?_ ?_ ?_ ?_ ?_
  · rw [hg', hαμ]
    exact hα
  · rw [hg', hβμ]
    exact hβ
  · have h1 := congrArg degree hαμ
    have h2 := congrArg degree hβμ
    rw [map_add] at h1 h2
    omega
  · intro k hk
    simp only [μ, tsub_apply, inf_apply] at hk ⊢
    omega
  · intro k hk h
    simp only [μ, tsub_apply, inf_apply] at hk
    rw [hg', add_right_comm, hαμ] at h
    exact hfail k (by omega) h

omit [Fintype σ] in
private theorem eq_of_le_of_degree_eq {δ γ : σ →₀ ℕ} (h : δ ≤ γ) (hd : degree δ = degree γ) :
    δ = γ := by
  obtain ⟨e, rfl⟩ := exists_add_of_le h
  rw [map_add, left_eq_add, degree_eq_zero_iff] at hd
  rw [hd, add_zero]

omit [Fintype σ] in
private theorem degree_eq_of_isHomogeneous {f : MvPolynomial σ ℝ} {d : ℕ}
    (hhom : f.IsHomogeneous d) {α : σ →₀ ℕ} (hα : α ∈ f.support) : degree α = d := by
  rw [degree_eq_weight_one]
  exact hhom (MvPolynomial.mem_support_iff.1 hα)

/-- **The support of a homogeneous `c`-Rayleigh polynomial is M-convex** (Brändén and Huh,
*Lorentzian polynomials*, Ann. of Math. 192 (2020), Theorem 2.23, for the directional form of the
`c`-Rayleigh property of `IsRayleigh`, which implies Definition 2.18). -/
theorem isMConvex_support_of_isRayleigh {c : ℝ} {d : ℕ}
    {f : MvPolynomial σ ℝ} (hhom : f.IsHomogeneous d) (hR : IsRayleigh c f) :
    IsMConvex (f.support : Set (σ →₀ ℕ)) := by
  classical
  intro α hα β hβ i hi
  have hα' : α ∈ f.support := hα
  have hβ' : β ∈ f.support := hβ
  have hdα := degree_eq_of_isHomogeneous hhom hα'
  have hdβ := degree_eq_of_isHomogeneous hhom hβ'
  set γ := α - single i 1
  have hile : single i 1 ≤ α := single_le_iff.2 (by omega)
  have hγα : γ + single i 1 = α := tsub_add_cancel_of_le hile
  have hγdeg : degree γ + 1 = d := by rw [← hdα, ← hγα, map_add, degree_single]
  obtain ⟨k, hk, δ, hδ, hle⟩ := hR.exists_add_single_mem_lowerSupport (α := γ)
    (mem_lowerSupport_of_le tsub_le_self (mem_lowerSupport_of_mem hα'))
    (mem_lowerSupport_of_mem hβ') (by omega)
  have hki : k ≠ i := by
    rintro rfl
    simp only [γ, tsub_apply, single_eq_same] at hk
    omega
  have hγk : γ k = α k := by simp [γ, hki.symm]
  refine ⟨k, by omega, ?_⟩
  have := eq_of_le_of_degree_eq hle
    (by rw [map_add, degree_single, degree_eq_of_isHomogeneous hhom hδ]; omega)
  rw [this]
  exact hδ

end MathlibExt.Combinatorics.Lorentzian
