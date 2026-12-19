/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.Group.CompactHomToReal
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Cubist cocycles on a compact group

Let $G$ be a compact commutative topological group, written additively, with its Haar measure of
total mass $1$. For $\varphi \colon G \to \mathbb{R}$, Moret-Bailly's operator $\mathcal{D}_n$
gives the function $\mathcal{D}_n(\varphi)$ on $G^n$ defined by

$$\mathcal{D}_n(\varphi)(x_1, \dots, x_n) = \sum_{\emptyset \ne I \subseteq \{1, \dots, n\}}
(-1)^{n + \# I} \, \varphi\Bigl(\sum_{i \in I} x_i\Bigr).$$

A continuous function $\psi \colon G^{n+1} \to \mathbb{R}$ which is a $2$-cocycle in
each pair of variables is $\mathcal{D}_{n+1}(\varphi)$ for exactly one continuous
$\varphi \colon G \to \mathbb{R}$, given by

$$\varphi(x) = (-1)^n \int_{G^n} \psi(x, u_1, \dots, u_n) \, du_1 \cdots du_n.$$

## Main definitions

* `CubistCocycle.diff n φ`: the function $\mathcal{D}_n(\varphi)$ on $G^n$.
* `CubistCocycle.iteratedIntegral μ n f`: the iterated integral
  $\int \cdots \int f(u_1, \dots, u_n) \, d\mu(u_1) \cdots d\mu(u_n)$, innermost over $u_1$.
* `CubistCocycle.IsPairwiseCocycle ψ`: $\psi$ is a $2$-cocycle in each pair of variables.

## Main results

* `CubistCocycle.eq_zero_of_diff_eq_zero`: on a compact group, a continuous $\rho$ with
  $\mathcal{D}_{n+1}(\rho) = 0$ is zero.
* `CubistCocycle.continuous_and_eq_diff_iff`: Moret-Bailly's lemma on cubist cocycles.
* `CubistCocycle.existsUnique_continuous_eq_diff`: its existence and uniqueness part.

## References

* L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985), Chapter II,
  Lemma 1.1.4, with the formula (1.1.4.1) and its proof, (1.1.4.2)–(1.1.4.4), pp. 43–44.
-/

@[expose] public section

open MeasureTheory Function Finset

namespace CubistCocycle

variable {G : Type*}

section Diff

variable [AddCommGroup G]

/-- **Moret-Bailly's operator $\mathcal{D}_n$**, for real-valued functions on a commutative group
$G$: for $\varphi \colon G \to \mathbb{R}$ and $x = (x_1, \dots, x_n) \in G^n$,

$$\mathcal{D}_n(\varphi)(x) = \sum_{\emptyset \ne I \subseteq \{1, \dots, n\}}
(-1)^{n + \# I} \, \varphi\Bigl(\sum_{i \in I} x_i\Bigr).$$ -/
noncomputable def diff (n : ℕ) (φ : G → ℝ) (x : Fin n → G) : ℝ :=
  ∑ I ∈ (univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
    (-1 : ℝ) ^ (n + I.card) * φ (∑ i ∈ I, x i)

/-- A function $\psi \colon G^n \to \mathbb{R}$ is a **$2$-cocycle in each pair of variables** if
for all positions $i < j$, all values of the other variables, and all $x, y, z \in G$, writing only
the variables in the positions $i$ and $j$,
$\psi(x + y, z) + \psi(x, y) = \psi(x, y + z) + \psi(y, z)$. -/
def IsPairwiseCocycle {n : ℕ} (ψ : (Fin n → G) → ℝ) : Prop :=
  ∀ i j : Fin n, i < j → ∀ (v : Fin n → G) (x y z : G),
    ψ (update (update v i (x + y)) j z) + ψ (update (update v i x) j y) =
      ψ (update (update v i x) j (y + z)) + ψ (update (update v i y) j z)

/-- The sum over all subsets, the empty one included. -/
private noncomputable def fullSum (n : ℕ) (φ : G → ℝ) (x : Fin n → G) : ℝ :=
  ∑ I : Finset (Fin n), (-1 : ℝ) ^ (n + I.card) * φ (∑ i ∈ I, x i)

private lemma diff_eq_fullSum (n : ℕ) (φ : G → ℝ) (x : Fin n → G) :
    diff n φ x = fullSum n φ x - (-1) ^ n * φ 0 := by
  have h : (univ : Finset (Finset (Fin n))).filter (fun I => ¬ I.Nonempty) = {∅} := by
    ext I
    simp [Finset.not_nonempty_iff_eq_empty]
  rw [diff, fullSum, ← sum_filter_add_sum_filter_not univ Finset.Nonempty, h]
  simp

private lemma fullSum_zero (φ : G → ℝ) (x : Fin 0 → G) : fullSum 0 φ x = φ 0 := by
  simp [fullSum, Finset.univ_unique, Finset.eq_empty_of_isEmpty]

private lemma fullSum_succ (n : ℕ) (φ : G → ℝ) (a : G) (x : Fin n → G) :
    fullSum (n + 1) φ (Fin.cons a x) = fullSum n (fun t => φ (a + t)) x - fullSum n φ x := by
  classical
  have hmap : ∀ e : Fin n ↪ Fin (n + 1), ((univ : Finset (Fin n)).map e).powerset =
      (univ : Finset (Finset (Fin n))).map (Finset.mapEmbedding e).toEmbedding := fun e => by
    ext t
    simp only [mem_powerset, subset_map_iff, subset_univ, true_and, mem_map, mem_univ,
      RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩
  rw [fullSum, ← Finset.powerset_univ, Fin.univ_succ, Finset.cons_eq_insert,
    sum_powerset_insert (by simp), hmap, sum_map, sum_map, fullSum, fullSum,
    sub_eq_neg_add, ← sum_neg_distrib]
  congr 1 <;> refine sum_congr rfl fun I _ => ?_ <;>
    simp [Finset.sum_insert, Finset.card_insert_of_notMem, Fin.succ_ne_zero,
      -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring

/-- The recursion for $\mathcal{D}$ in its first two variables:
$\mathcal{D}_{n+2}(\varphi)(a, b, w) = \mathcal{D}_{n+1}(\varphi)(a + b, w) -
\mathcal{D}_{n+1}(\varphi)(a, w) - \mathcal{D}_{n+1}(\varphi)(b, w)$. -/
theorem diff_cons_cons (n : ℕ) (φ : G → ℝ) (a b : G) (w : Fin n → G) :
    diff (n + 1 + 1) φ (Fin.cons a (Fin.cons b w)) =
      diff (n + 1) φ (Fin.cons (a + b) w) - diff (n + 1) φ (Fin.cons a w) -
        diff (n + 1) φ (Fin.cons b w) := by
  simp only [diff_eq_fullSum, fullSum_succ, add_assoc]
  ring

/-- $\mathcal{D}_1(\varphi)(x) = \varphi(x_1)$. -/
theorem diff_one (φ : G → ℝ) (x : Fin 1 → G) : diff 1 φ x = φ (x 0) := by
  rw [← Fin.cons_self_tail x, diff_eq_fullSum, fullSum_succ, fullSum_zero, fullSum_zero]
  simp

/-- $\mathcal{D}_n(\varphi - \chi) = \mathcal{D}_n(\varphi) - \mathcal{D}_n(\chi)$. -/
theorem diff_sub (n : ℕ) (φ χ : G → ℝ) (x : Fin n → G) :
    diff n (φ - χ) x = diff n φ x - diff n χ x := by
  simp [diff, mul_sub, sum_sub_distrib]

/-- $\mathcal{D}_n(-\varphi) = -\mathcal{D}_n(\varphi)$. -/
theorem diff_neg (n : ℕ) (φ : G → ℝ) (x : Fin n → G) :
    diff n (fun t => -φ t) x = -diff n φ x := by
  simp [diff, sum_neg_distrib]

/-- If addition on the commutative group $G$ is continuous and $\varphi \colon G \to \mathbb{R}$
is continuous, then $\mathcal{D}_n(\varphi)$ is continuous. -/
theorem continuous_diff [TopologicalSpace G] [ContinuousAdd G] (n : ℕ) {φ : G → ℝ}
    (hφ : Continuous φ) : Continuous (diff n φ) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (hφ.comp (continuous_finsetSum _ fun i _ => continuous_apply i))

/-- **Pointed maps on a compact group.** Let $G$ be a compact commutative topological group and
$\rho \colon G \to \mathbb{R}$ a continuous function with $\mathcal{D}_{n+1}(\rho) = 0$. Then
$\rho = 0$. -/
theorem eq_zero_of_diff_eq_zero [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] :
    ∀ (n : ℕ) (ρ : G → ℝ), Continuous ρ → diff (n + 1) ρ = 0 → ρ = 0
  | 0, ρ, _, h => funext fun t => by simpa [diff_one] using congrFun h fun _ => t
  | n + 1, ρ, hρ, h => by
    refine eq_zero_of_diff_eq_zero n ρ hρ (funext fun x => ?_)
    rw [← Fin.cons_self_tail x]
    let f : G →+ ℝ := AddMonoidHom.mk' (fun a => diff (n + 1) ρ (Fin.cons a (Fin.tail x)))
      fun a b => by
        have hab := congrFun h (Fin.cons a (Fin.cons b (Fin.tail x)))
        rw [diff_cons_cons, Pi.zero_apply] at hab
        linarith
    have hf : Continuous f :=
      (continuous_diff (n + 1) hρ).comp (continuous_id.finCons (A := fun _ => G) continuous_const)
    exact DFunLike.congr_fun (AddMonoidHom.eq_zero_of_continuous_of_compactSpace f hf) (x 0)

end Diff

/-- The **iterated integral** $\int \cdots \int f(u_1, \dots, u_n) \, d\mu(u_1) \cdots
d\mu(u_n)$ of $f \colon G^n \to \mathbb{R}$, integrating first over $u_1$.

It is iterated rather than an integral for `Measure.pi` to keep the proofs simple: each step is a
one-variable integral of a continuous function, so no measurability of $f$ for the product
$\sigma$-algebra has to be proved. -/
noncomputable def iteratedIntegral [MeasurableSpace G] (μ : Measure G) :
    (n : ℕ) → ((Fin n → G) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n + 1, f => iteratedIntegral μ n fun v => ∫ u, f (Fin.cons u v) ∂μ

section Continuity

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsFiniteMeasure μ]

private lemma continuous_integral_of_continuous {Z : Type*}
    [TopologicalSpace Z] {f : Z → G → ℝ} (hf : Continuous (uncurry f)) :
    Continuous fun z => ∫ u, f z u ∂μ := by
  have h : Continuous fun g : C(G, ℝ) => ∫ u, g u ∂μ := by
    have heq : (fun g : C(G, ℝ) => ∫ u, g u ∂μ) =
        fun g => ∫ u, (ContinuousMap.toLp 1 μ ℝ g : G → ℝ) u ∂μ :=
      funext fun g => (integral_congr_ae (ContinuousMap.coeFn_toLp μ g)).symm
    rw [heq]
    exact continuous_integral.comp (ContinuousMap.toLp 1 μ ℝ).continuous
  exact h.comp (ContinuousMap.curry ⟨uncurry f, hf⟩).continuous

private lemma continuous_iteratedIntegral {Z : Type*} [TopologicalSpace Z] :
    ∀ (n : ℕ) {f : Z → (Fin n → G) → ℝ}, Continuous (uncurry f) →
      Continuous fun z => iteratedIntegral μ n (f z)
  | 0, f, hf => by
    simp only [iteratedIntegral]
    exact hf.comp (continuous_id.prodMk continuous_const)
  | n + 1, f, hf => by
    simp only [iteratedIntegral]
    refine continuous_iteratedIntegral n (f := fun z v => ∫ u, f z (Fin.cons u v) ∂μ) ?_
    exact continuous_integral_of_continuous μ
      (f := fun (p : Z × (Fin n → G)) u => f p.1 (Fin.cons u p.2))
      (hf.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.finCons (A := fun _ => G) (continuous_snd.comp continuous_fst))))

private lemma integrable_of_continuous {f : G → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_formula (n : ℕ) {ψ : (Fin (n + 1) → G) → ℝ} (hψ : Continuous ψ) :
    Continuous fun x => (-1) ^ n * iteratedIntegral μ n fun u => ψ (Fin.cons x u) :=
  continuous_const.mul (continuous_iteratedIntegral μ n (f := fun x u => ψ (Fin.cons x u))
    (hψ.comp (continuous_fst.finCons (A := fun _ => G) continuous_snd)))

end Continuity

section Main

variable [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

private theorem eq_diff_formula : ∀ (n : ℕ) (ψ : (Fin (n + 1) → G) → ℝ), Continuous ψ →
    IsPairwiseCocycle ψ →
      ψ = diff (n + 1) fun x => (-1) ^ n * iteratedIntegral μ n fun u => ψ (Fin.cons x u)
  | 0, ψ, _, _ => funext fun x => by
    have hx : (Fin.cons (x 0) Fin.elim0 : Fin 1 → G) = x := by
      ext i
      rw [Fin.fin_one_eq_zero i]
      rfl
    simp [diff_one, iteratedIntegral, hx]
  | n + 1, ψ, hψ, hc => by
    -- integrate out the second variable
    let A : (Fin (n + 1) → G) → ℝ := fun w => ∫ u, ψ (Fin.insertNth 1 u w) ∂μ
    have hins : ∀ (t u : G) (w : Fin n → G),
        (Fin.insertNth 1 u (Fin.cons t w : Fin (n + 1) → G) : Fin (n + 2) → G) =
          Fin.cons t (Fin.cons u w) := fun t u w => by
      rw [← Fin.succ_zero_eq_one, Fin.insertNth_succ_cons, Fin.insertNth_zero']
    have hcont : ∀ w : Fin (n + 1) → G, Continuous fun u => ψ (Fin.insertNth 1 u w) :=
      fun w => hψ.comp (continuous_id.finInsertNth (A := fun _ => G) 1 continuous_const)
    have hAc : Continuous A := continuous_integral_of_continuous μ
      (f := fun w u => ψ (Fin.insertNth 1 u w))
      (hψ.comp (continuous_snd.finInsertNth (A := fun _ => G) 1 continuous_fst))
    have hAcoc : IsPairwiseCocycle A := by
      intro i j hij v x y z
      simp only [A]
      rw [← integral_add (integrable_of_continuous μ (hcont _))
          (integrable_of_continuous μ (hcont _)),
        ← integral_add (integrable_of_continuous μ (hcont _))
          (integrable_of_continuous μ (hcont _))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [Fin.insertNth_update]
      exact hc _ _ (Fin.strictMono_succAbove 1 hij) _ x y z
    have hIH := eq_diff_formula n A hAc hAcoc
    -- the two formulas differ by a sign
    have hφ : (fun x => (-1) ^ (n + 1) * iteratedIntegral μ (n + 1) fun u => ψ (Fin.cons x u)) =
        fun x => -((-1) ^ n * iteratedIntegral μ n fun u => A (Fin.cons x u)) := by
      funext x
      simp only [iteratedIntegral, A, hins, pow_succ]
      ring
    -- the cocycle relation in the first two variables, integrated over the second
    have hkey : ∀ (a b : G) (w : Fin n → G), ψ (Fin.cons a (Fin.cons b w)) =
        A (Fin.cons a w) + A (Fin.cons b w) - A (Fin.cons (a + b) w) := by
      intro a b w
      have hcu : ∀ t, Continuous fun u => ψ (Fin.cons t (Fin.cons u w)) := fun t =>
        hψ.comp (continuous_const.finCons (A := fun _ => G)
          (continuous_id.finCons (A := fun _ => G) continuous_const))
      have hupd : ∀ x y : G, update (update (Fin.cons a (Fin.cons b w) : Fin (n + 2) → G) 0 x)
          1 y = Fin.cons x (Fin.cons y w) := fun x y => by
        rw [Fin.update_cons_zero, ← Fin.succ_zero_eq_one, ← Fin.cons_update, Fin.update_cons_zero]
      have hpt : ∀ u, ψ (Fin.cons (a + b) (Fin.cons u w)) + ψ (Fin.cons a (Fin.cons b w)) =
          ψ (Fin.cons a (Fin.cons (b + u) w)) + ψ (Fin.cons b (Fin.cons u w)) := fun u => by
        have h := hc 0 1 Fin.zero_lt_one (Fin.cons a (Fin.cons b w)) a b u
        rwa [hupd, hupd, hupd, hupd] at h
      have hint := integral_congr_ae (μ := μ) (Filter.Eventually.of_forall hpt)
      have htr := integral_add_left_eq_self (μ := μ) (fun u => ψ (Fin.cons a (Fin.cons u w))) b
      rw [integral_add (integrable_of_continuous μ (hcu _)) (integrable_const _),
        integral_add (integrable_of_continuous μ (f := fun u => ψ (Fin.cons a (Fin.cons (b + u) w)))
          ((hcu a).comp (continuous_const.add continuous_id)))
          (integrable_of_continuous μ (hcu _)),
        integral_const, probReal_univ, one_smul] at hint
      simp only [A, hins]
      linarith
    funext x
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail (Fin.tail x), hφ, diff_cons_cons,
      diff_neg, diff_neg, diff_neg, ← congrFun hIH, ← congrFun hIH, ← congrFun hIH, hkey]
    ring

/-- **Moret-Bailly's lemma on cubist cocycles.** Let $G$ be a compact commutative topological
group, written additively, $\mu$ its Haar measure of total mass $1$, $n$ a natural number, and
$\psi \colon G^{n+1} \to \mathbb{R}$ a continuous function which is a $2$-cocycle in each pair of
variables (`IsPairwiseCocycle`). Then a function $\varphi \colon G \to \mathbb{R}$ is continuous
with $\psi = \mathcal{D}_{n+1}(\varphi)$ if and only if, for all $x \in G$,

$$\varphi(x) = (-1)^n \int_{G^n} \psi(x, u_1, \dots, u_n) \, d\mu(u_1) \cdots d\mu(u_n),$$

as an iterated integral, innermost over $u_1$. So there is a unique continuous
$\varphi$ with $\psi = \mathcal{D}_{n+1}(\varphi)$, and it is given by this formula.

This is Lemma 1.1.4 of Chapter II, with the formula (1.1.4.1), pp. 43–44, of L. Moret-Bailly,
*Pinceaux de variétés abéliennes*, Astérisque 129 (1985), whose $n \ge 2$ is $n + 1$ here; the
case $n = 0$ of one variable is included. -/
theorem continuous_and_eq_diff_iff (n : ℕ) {ψ : (Fin (n + 1) → G) → ℝ} (hψ : Continuous ψ)
    (hc : IsPairwiseCocycle ψ) (φ : G → ℝ) :
    Continuous φ ∧ ψ = diff (n + 1) φ ↔
      φ = fun x => (-1) ^ n * iteratedIntegral μ n fun u => ψ (Fin.cons x u) := by
  constructor
  · rintro ⟨hφ, h⟩
    have h0 := eq_zero_of_diff_eq_zero n _ (hφ.sub (continuous_formula μ n hψ)) (funext fun x => by
      rw [diff_sub, ← h, ← eq_diff_formula μ n ψ hψ hc, sub_self, Pi.zero_apply])
    funext x
    exact sub_eq_zero.mp (congrFun h0 x)
  · rintro rfl
    exact ⟨continuous_formula μ n hψ, eq_diff_formula μ n ψ hψ hc⟩

include μ in
/-- **Cubist cocycles on a compact group, existence and uniqueness.** Under the hypotheses of
`continuous_and_eq_diff_iff`, there is a unique continuous $\varphi \colon G \to \mathbb{R}$ with
$\psi = \mathcal{D}_{n+1}(\varphi)$. -/
theorem existsUnique_continuous_eq_diff (n : ℕ) {ψ : (Fin (n + 1) → G) → ℝ} (hψ : Continuous ψ)
    (hc : IsPairwiseCocycle ψ) : ∃! φ : G → ℝ, Continuous φ ∧ ψ = diff (n + 1) φ :=
  ⟨_, (continuous_and_eq_diff_iff μ n hψ hc _).2 rfl,
    fun φ hφ => (continuous_and_eq_diff_iff μ n hψ hc φ).1 hφ⟩

end Main

end CubistCocycle
