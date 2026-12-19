/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.ExpanderChernoff
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Uniform bit seeds for an expander-walk averaging sampler

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorems 4.22–4.23, pp. 98–101. The source states asymptotic existence. Here a simple
regular graph with dyadic degree, a neighbor enumeration and sufficient contraction relative to ε
are supplied. The code proves counts and acceptance error, not an explicit family construction.
-/

public section

namespace MathlibExt.InformationTheory.SpectralWalkSampler

open Finset Matrix MathlibExt.Combinatorics.SpectralExpander
open MathlibExt.GraphTheory.SpectralExpanderWanted

private abbrev Bits (m : ℕ) := Fin m → Bool

-- Split a bit string into the start vertex and one independent label per move.
private def unpack (m b t : ℕ) : Bits (m + t * b) ≃ Bits m × (Fin t → Bits b) :=
  (Fin.appendEquiv m (t * b)).symm.trans ((Equiv.refl _).prodCongr
    ((finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)))

private def path {V L : Type*} (next : V → L → V) {t : ℕ} (z : V × (Fin t → L)) :
    Fin (t + 1) → V := Fin.induction z.1 (fun i w ↦ next w (z.2 i))

/-- **Walk sampler from a packed bit seed.**
Given a graph on $m$-bit vertices and at every vertex a bijection from $b$-bit labels to its
neighbors, split a seed of length $m+tb$ into a start and $t$ successive labels. Return the
$t+1$ visited vertices, counting the start and retaining repeated visits; no rounding or
rejection sampling is used. The neighbor bijections are inputs to the evaluator.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, discussion of Theorem 4.23, pp. 100–101: the text counts random bits asymptotically; the
packed dyadic evaluator is defined here. -/
@[expose] def sample {m b : ℕ} (G : SimpleGraph (Fin m → Bool))
    (ports : ∀ v, (Fin b → Bool) ≃ G.neighborSet v) (t : ℕ) (z : Fin (m + t * b) → Bool) :
    Fin (t + 1) → (Fin m → Bool) :=
  let blocks := (Fin.appendEquiv m (t * b)).symm z
  Fin.induction blocks.1 (fun i v ↦ (ports v (fun j ↦ blocks.2 (finProdFinEquiv (i, j)))).val)

private abbrev Valid {V : Type*} (G : SimpleGraph V) {t : ℕ} (w : Fin (t + 1) → V) :=
  ∀ i : Fin t, G.Adj (w i.castSucc) (w i.succ)

private def paths {m b : ℕ} (G : SimpleGraph (Bits m))
    (ports : ∀ v, Bits b ≃ G.neighborSet v) (t : ℕ) :
    Bits (m + t * b) ≃ {w : Fin (t + 1) → Bits m // Valid G w} := by
  let next v l := (ports v l).val
  refine (unpack m b t).trans { toFun := fun z ↦ ⟨path next z, ?_⟩,
                                invFun := fun w ↦ (w.val 0, fun i ↦ (ports (w.val i.castSucc)).symm
                                  ⟨w.val i.succ, w.property i⟩),
                                left_inv := ?_, right_inv := ?_ }
  · intro i; exact (ports ((path next z) i.castSucc) (z.2 i)).2
  · intro z; apply Prod.ext
    · rfl
    · funext i
      exact (ports ((path next z) i.castSucc)).symm_apply_apply (z.2 i)
  · intro w; apply Subtype.ext; funext i
    let lab (i : Fin t) := (ports (w.val i.castSucc)).symm ⟨w.val i.succ, w.property i⟩
    change path next (w.val 0, lab) i = w.val i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      change next (path next (w.val 0, lab) i.castSucc) (lab i) = w.val i.succ
      rw [ih]; simp [next, lab]

/-- **Exact law of labeled dyadic walks.**
On an $m$-bit vertex set let a simple graph be regular of degree $2^b$, with decidable
adjacency and given bijections from $b$-bit labels to neighbors. For every decidable event on
$t+1$ visited vertices, the fraction of all $m+tb$-bit seeds giving that event is its walk
probability from a uniform start. This identifies one common random seed law for all tests.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorems 4.22–4.23, pp. 98–101: the source uses uniform walks; the finite seed-to-path
counting identity for supplied dyadic graphs is proved here. -/
theorem walk_fraction {m b : ℕ} (G : SimpleGraph (Fin m → Bool)) [DecidableRel G.Adj]
    (hg : G.IsRegularOfDegree (2 ^ b)) (ports : ∀ v, (Fin b → Bool) ≃ G.neighborSet v)
    (t : ℕ) (P : (Fin (t + 1) → (Fin m → Bool)) → Prop) [DecidablePred P] :
    (#{z | P (sample G ports t z)} : ℝ) / 2 ^ (m + t * b) =
      walkProb G (2 ^ b) hg (by positivity) t P := by
  classical
  let E := paths G ports t
  let A := univ.filter (fun w : Fin (t + 1) → Bits m ↦ Valid G w)
  let c : ℝ := 1 / 2 ^ (m + t * b)
  have hcard : Fintype.card (Bits m) = 2 ^ m := by simp [Bits]
  have weight (w : Fin (t + 1) → Bits m) :
      (1 / Fintype.card (Bits m) : ℝ) * (∏ i : Fin t,
        G.adjMatrix ℝ (w i.castSucc) (w i.succ) / (2 ^ b : ℕ)) = if Valid G w then c else 0 := by
    by_cases h : Valid G w
    · rw [ite_eq_left h, hcard]
      simp only [SimpleGraph.adjMatrix_apply, h, ite_true, Nat.cast_pow, Nat.cast_ofNat,
        prod_const, card_univ, Fintype.card_fin, c, pow_add, Nat.mul_comm t b, pow_mul, div_pow]
      field_simp; simp
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [prod_eq_zero (mem_univ i) (by simp [SimpleGraph.adjMatrix_apply, hi])]
      simp [h]
  let F (w : Fin (t + 1) → Bits m) := if P w then c else 0
  have counted : (#{z | P (sample G ports t z)} : ℝ) / 2 ^ (m + t * b) =
      ∑ z, F ((E z).val) := by
    change _ = ∑ z, if P (sample G ports t z) then c else 0
    simp [c, sum_ite, div_eq_mul_inv]
  rw [counted, E.sum_comp (fun u ↦ F u.val), ← sum_subtype A (fun w ↦ by simp [A]) F]
  unfold walkProb
  apply Eq.trans (sum_filter (fun w ↦ Valid G w) F)
  apply sum_congr rfl; intro w _
  rw [weight]; by_cases hp : P w <;> by_cases hv : Valid G w <;> simp [F, hp, hv]

/-- **Rounded sample count from a two-sided exponential tail.**
For a positive tail coefficient $C$, accuracy $\varepsilon>0$ and failure budget
$0<\delta\le1$, choose the ceiling of $4\ln(2/\delta)/(C\varepsilon^2)$,
with a minimum of one sample. This counts visited vertices, including the starting vertex,
not edges. The logarithm is natural.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.23, p. 101: the source gives an asymptotic sample count; this rounded
prescription in terms of a Chernoff coefficient is defined here. -/
@[expose] noncomputable def samples (C ε δ : ℝ) : ℕ := max 1 ⌈4 * Real.log (2 / δ) / (C * ε ^ 2)⌉₊

private lemma schedule {C ε δ : ℝ} (hc : 0 < C) (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1) :
    let n := samples C ε δ
    1 ≤ n ∧ (n : ℝ) < 4 * Real.log (2 / δ) / (C * ε ^ 2) + 1 ∧
      2 * Real.exp (-(C * (ε / 2) ^ 2 * n)) ≤ δ := by
  intro n
  let x := 4 * Real.log (2 / δ) / (C * ε ^ 2)
  have hl : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hd).mpr (by linarith))
  have hx : 0 < x := div_pos (mul_pos (by norm_num) hl) (mul_pos hc (sq_pos_of_pos he))
  have hpos : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  have hn : n = ⌈x⌉₊ := max_eq_right hpos
  rw [hn]
  refine ⟨hpos, Nat.ceil_lt_add_one hx.le, ?_⟩
  have hle := (div_le_iff₀ (mul_pos hc (sq_pos_of_pos he))).mp (Nat.le_ceil x)
  have hlog : -(C * (ε / 2) ^ 2 * ⌈x⌉₊) ≤ -Real.log (2 / δ) := by linarith only [hle]
  calc _ ≤ 2 * Real.exp (-Real.log (2 / δ)) := by gcongr
       _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

/-- **Signed error of a walk average.**
For a real function on a finite nonempty vertex set and a sequence of $t+1$ vertices, take the
arithmetic mean along that sequence minus the uniform mean over all vertices. Each visit is
one sample, including repeats. Neither the path nor the test must be injective.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.22, p. 98: the text bounds the deviation of a bounded test along a regular walk;
its signed finite average is defined here. -/
@[expose] noncomputable def deviation {V : Type*} [Fintype V] {t : ℕ} (f : V → ℝ)
    (w : Fin (t + 1) → V) : ℝ :=
  (1 / (t + 1 : ℝ)) * ∑ i, f (w i) - (1 / Fintype.card V : ℝ) * ∑ v, f v

private lemma frac_mono {s : ℕ} {P Q : Bits s → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ z, P z → Q z) : (#{z | P z} : ℝ) / 2 ^ s ≤ (#{z | Q z} : ℝ) / 2 ^ s := by
  gcongr
  apply h

/-- **A single dyadic sampler works for every bounded test with a rounded sample budget.**
There is an absolute $C>0$. Let a supplied simple regular graph on $m$-bit vertices have
degree $2^b$, decidable adjacency, and centered contraction bound $\lambda\le\varepsilon/2$.
Use a bijective $b$-bit numbering of each neighborhood, $0<\varepsilon$ and $0<\delta\le1$.
For $n=\max(1,\lceil 4\ln(2/\delta)/(C\varepsilon^2)\rceil)$ samples, exactly $m+(n-1)b$
seed bits give a uniform start and $n-1$ independent uniform labels; the difference $n-1$ is
nonnegative. For every real $[0,1]$-valued test the fraction of seeds having absolute error
at least $\varepsilon$ is at most $\delta$, as is the one-sided upper-tail fraction. The
sampling map does not depend on the test. The sample count is less than the unrounded
quantity plus one. This assumes the indicated graph at the requested accuracy.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorems 4.22–4.23, pp. 98–101: regular digraph walks give an asymptotic sampler by
powering to small contraction. Here the existing simple-graph Chernoff bound supplies the
absolute coefficient; the finite bit sampler and ceiling are proved for a supplied sufficiently
mixing graph, without assuming that graph powers remain simple. -/
theorem dyadic_sampler : ∃ C : ℝ, 0 < C ∧ ∀ (m b : ℕ) (G : SimpleGraph (Fin m → Bool))
    [DecidableRel G.Adj] (lam ε δ : ℝ), IsSpectralExpander G (2 ^ b) lam → lam ≤ ε / 2 →
    0 < ε → 0 < δ → δ ≤ 1 → ∀ ports : ∀ v, (Fin b → Bool) ≃ G.neighborSet v,
    let n := samples C ε δ
    let t := n - 1
    n = t + 1 ∧ (n : ℝ) < 4 * Real.log (2 / δ) / (C * ε ^ 2) + 1 ∧
      ∀ f : (Fin m → Bool) → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
        (#{z | ε ≤ |deviation f (sample G ports t z)|} : ℝ) / 2 ^ (m + t * b) ≤ δ ∧
        (#{z | ε ≤ deviation f (sample G ports t z)} : ℝ) / 2 ^ (m + t * b) ≤ δ := by
  obtain ⟨C, hc, tail⟩ := chernoff_bound_expander_walk
  refine ⟨C, hc, ?_⟩
  intro m b G _ lam ε δ hG hlam he hd hd' ports n t
  obtain ⟨hn, hlen, hδ⟩ := schedule hc he hd hd'
  have ht : n = t + 1 := (Nat.sub_add_cancel hn).symm
  refine ⟨ht, hlen, fun f hf ↦ ?_⟩
  let F := fun z ↦ deviation f (sample G ports t z)
  have h₀ := tail (Bits m) G (2 ^ b) lam hG (by positivity) f hf t (ε / 2) (by positivity)
  have hfrac : (#{z | lam + ε / 2 ≤ |F z|} : ℝ) / 2 ^ (m + t * b) ≤ δ := by
    rw [walk_fraction G hG.1 ports t (fun w ↦ lam + ε / 2 ≤ |deviation f w|)]
    refine h₀.trans ?_
    change 2 * Real.exp (-(C * (ε / 2) ^ 2 * (n : ℝ))) ≤ δ at hδ
    simpa only [ht, Nat.cast_add, Nat.cast_one] using hδ
  have htwo : (#{z | ε ≤ |F z|} : ℝ) / 2 ^ (m + t * b) ≤ δ :=
    (frac_mono fun z (hz : ε ≤ |F z|) ↦ (by linarith : lam + ε / 2 ≤ ε).trans hz).trans hfrac
  exact ⟨htwo, (frac_mono fun z hz ↦ hz.trans (le_abs_self (F z))).trans htwo⟩

private lemma power_small {ρ ε : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (he : 0 < ε) :
    let k := ⌈Real.log (2 / ε) / (-Real.log ρ)⌉₊
    ρ ^ k ≤ ε / 2 := by
  intro k
  have hlog := Real.log_neg hρ hρ'
  have h := (div_le_iff₀ (neg_pos.mpr hlog)).mp (Nat.le_ceil (Real.log (2 / ε) / (-Real.log ρ)))
  change Real.log (2 / ε) ≤ (k : ℝ) * (-Real.log ρ) at h
  apply (Real.log_le_log_iff (pow_pos hρ _) (by positivity)).mp
  rw [Real.log_div (by norm_num) he.ne'] at h
  rw [Real.log_pow, Real.log_div he.ne' (by norm_num)]; linarith

/-- **Bit budget at the logarithmic walk scale.**
Fix $0<ρ<1$, $0<ε,δ≤1$, an initial vertex length $m$ and a per-step label width $r$. Choose
$k=⌈\ln(2/ε)/(-\ln ρ)⌉$. Supply a simple graph on the $m$-bit vertices with degree $2^b$,
$b≤rk$, contraction at most $ρ^k$, and decidable adjacency. There is a sampler for all tests into
$[0,1]$ using $n$ samples and exactly $m+(n-1)b$ fair bits, with two-sided failure at most $δ$.
Here $n$ uses the same ceiling formula for an absolute $C>0$, and the bit count is at most
$m+[4\ln(2/δ)/(Cε^2)]r[1+\ln(2/ε)/(-\ln ρ)]$. Neighbor numberings need not be supplied.
This is conditional on the graph at the selected scale; it does not assert that ordinary
powers of a given loopless simple graph are simple, or that a suitable graph exists for all $m$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.23 and preceding discussion, pp. 100–101: Vadhan uses graph powers for asymptotic
bit bounds. The explicit rounded budget below is proved here for a supplied simple graph with the
corresponding degree and contraction. -/
theorem logarithmic_budget : ∃ C : ℝ, 0 < C ∧ ∀ (m r : ℕ) (ρ ε δ : ℝ), 0 < ρ → ρ < 1 →
    0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    let k := ⌈Real.log (2 / ε) / (-Real.log ρ)⌉₊
    let n := samples C ε δ
    let t := n - 1
    ∀ (b : ℕ) (G : SimpleGraph (Fin m → Bool)) [DecidableRel G.Adj], b ≤ r * k →
      IsSpectralExpander G (2 ^ b) (ρ ^ k) →
      ∃ ports : ∀ v, (Fin b → Bool) ≃ G.neighborSet v,
        (m + t * b : ℕ) ≤ (m : ℝ) +
          (4 * Real.log (2 / δ) / (C * ε ^ 2)) * r * (1 + Real.log (2 / ε) / (-Real.log ρ)) ∧
        ∀ f : (Fin m → Bool) → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
          (#{z | ε ≤ |deviation f (sample G ports t z)|} : ℝ) / 2 ^ (m + t * b) ≤ δ := by
  obtain ⟨C, hc, sample_ok⟩ := dyadic_sampler
  refine ⟨C, hc, ?_⟩
  intro m r ρ ε δ hρ hρ' he he' hd hd' k n t b G _ hb hg
  classical
  let ports (v : Bits m) : Bits b ≃ G.neighborSet v := Fintype.equivOfCardEq (by
    rw [G.card_neighborSet_eq_degree, hg.1.degree_eq]; simp [Bits])
  have h := sample_ok m b G _ ε δ hg (power_small hρ hρ' he) he hd hd' ports
  change n = t + 1 ∧ (n : ℝ) < _ ∧ _ at h
  refine ⟨ports, ?_, fun f hf ↦ (h.2.2 f hf).1⟩
  have hlen := h.2.1
  rw [h.1, Nat.cast_add, Nat.cast_one] at hlen
  have ht : (t : ℝ) ≤ 4 * Real.log (2 / δ) / (C * ε ^ 2) := by linarith
  have hk := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg ((one_le_div he).mpr
    (by linarith : ε ≤ 2)))
    (neg_nonneg.mpr (Real.log_neg hρ hρ').le))
  change (k : ℝ) < _ at hk
  have hb' : (b : ℝ) ≤ r * (k : ℝ) := by exact_mod_cast hb
  have hk' : (k : ℝ) ≤ 1 + Real.log (2 / ε) / (-Real.log ρ) := by linarith only [hk]
  have hbw := hb'.trans (mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg r))
  push_cast; rw [mul_assoc (4 * _ / _)]
  exact add_le_add_right (mul_le_mul ht hbw (Nat.cast_nonneg _) ((Nat.cast_nonneg t).trans ht)) _

end MathlibExt.InformationTheory.SpectralWalkSampler
