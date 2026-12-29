/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ToricCode
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Toric-code coset probabilities on the Nishimori line

The finite identity uses the code's labelled edges as bonds of the dual lattice. In particular,
for side length two, parallel bonds are counted separately. Summing the actual Bernoulli weights
rather than proportional weights gives the prefactor, and the global spin flip gives the factor
one half. The statement concerns likelihoods at fixed side length, not the location of a phase
transition or a decoding threshold.

## References

- [E. Dennis, A. Kitaev, A. Landahl and J. Preskill, *Topological quantum memory*
  (§IV.D, equations (15)–(25); §IV.E)][dennis2002topological].
-/

open Finset
open scoped BigOperators

namespace Cslib.CodingTheory.ToricCode

/-- **Other face incident to a torus edge.** Besides the face based at the starting vertex,
the other incident face lies one step down for a horizontal edge and one step left for a
vertical edge, with coordinates taken modulo the side length.

Source: derived here. -/
@[expose] public def otherFace {L : ℕ} (e : Edge L) : ZMod L × ZMod L :=
  if e.2 then (e.1.1 - 1, e.1.2) else (e.1.1, e.1.2 - 1)

private lemma mem_plaquette_iff_faces {L : ℕ} (e : Edge L) (f : ZMod L × ZMod L) :
    e ∈ plaquette f.1 f.2 ↔ f = e.1 ∨ f = otherFace e := by
  rcases e with ⟨⟨a,b⟩,d⟩
  rcases f with ⟨x,y⟩
  cases d <;> simp [mem_plaquette_iff, otherFace, eq_sub_iff_add_eq, eq_comm]

private lemma faces_ne {L : ℕ} (hL : 2 ≤ L) (e : Edge L) : e.1 ≠ otherFace e := by
  let _ : Fact (1 < L) := ⟨by omega⟩
  rcases e with ⟨⟨a,b⟩,d⟩
  cases d
  · intro h
    exact one_ne_zero (sub_eq_self.mp (congrArg Prod.snd h).symm)
  · intro h
    exact one_ne_zero (sub_eq_self.mp (congrArg Prod.fst h).symm)

/-- **Plaquette stabilizer mask.** For a binary plaquette assignment, add the masks of its
selected plaquette boundaries
modulo two. At an edge, the sum counts just selected faces incident to that edge.

Source: derived here from the plaquette generators in
[E. Dennis et al., *Topological quantum memory* (§III.A; §IV.D, equation (20))]
[dennis2002topological]. -/
@[expose] public def zBoundary {L : ℕ} [NeZero L] (s : (ZMod L × ZMod L) → ZMod 2) :
    Edge L → ZMod 2 := fun e => ∑ f : ZMod L × ZMod L, if e ∈ plaquette f.1 f.2 then s f else 0

/-- The boundary is the binary sum of the face-check rows, with a row selected exactly
when the corresponding plaquette bit is one.

Source: derived here. -/
public theorem zBoundary_eq_faceChecks {L : ℕ} [NeZero L]
    (s : (ZMod L × ZMod L) → ZMod 2) (e : Edge L) :
    zBoundary s e = ∑ f : ZMod L × ZMod L, s f * (faceCheck f.1 f.2).z (edgeEquiv L e) := by
  simp only [zBoundary, faceCheck_z_edge, mul_ite, mul_one, mul_zero]

private lemma zBoundary_apply {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (s : (ZMod L × ZMod L) → ZMod 2) (e : Edge L) :
    zBoundary s e = s e.1 + s (otherFace e) := by
  classical
  unfold zBoundary
  have he (f : ZMod L × ZMod L) :
      e ∈ plaquette f.1 f.2 ↔ f ∈ ({e.1, otherFace e} : Finset (ZMod L × ZMod L)) := by
    simpa only [mem_insert, mem_singleton] using mem_plaquette_iff_faces e f
  simp_rw [he]
  rw [sum_ite_mem_eq, sum_insert (by simpa only [mem_singleton] using faces_ne hL e),
    sum_singleton]

private lemma periodic_const {L : ℕ} [NeZero L] (f : ZMod L → ZMod 2)
    (h : ∀ x, f (x + 1) = f x) (x : ZMod L) : f x = f 0 := by
  have hnat (n : ℕ) : f (n : ZMod L) = f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, h, ih]
  simpa only [ZMod.natCast_zmod_val] using hnat x.val

private lemma zBoundary_flip {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (s : (ZMod L × ZMod L) → ZMod 2) :
    zBoundary (s + 1) = zBoundary s := by
  funext e
  rw [zBoundary_apply hL, zBoundary_apply hL]
  change (s e.1 + 1) + (s (otherFace e) + 1) = _
  rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]

private lemma bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have hb := b.val_lt
  have h : b.val = 0 ∨ b.val = 1 := by omega
  have hcast : (b.val : ZMod 2) = b := ZMod.natCast_zmod_val b
  rcases h with h | h
  · left
    simpa only [h, Nat.cast_zero] using hcast.symm
  · right
    simpa only [h, Nat.cast_one] using hcast.symm

/-- For side length at least two, two plaquette assignments give the same stabilizer mask
exactly when they agree or differ by the global flip of every plaquette bit.

Source: derived here. -/
public theorem zBoundary_eq_iff {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (s t : (ZMod L × ZMod L) → ZMod 2) : zBoundary t = zBoundary s ↔ t = s ∨ t = s + 1 := by
  constructor
  · intro h
    let δ (f : ZMod L × ZMod L) := t f - s f
    have hx (x y : ZMod L) : δ (x + 1, y) = δ (x, y) := by
      have H := congrFun h ((x + 1,y),true)
      simp only [zBoundary_apply hL, otherFace, ite_true, add_sub_cancel_right] at H
      have H' : δ (x + 1, y) = -δ (x, y) := by
        dsimp [δ]
        linear_combination H
      exact H'.trans (CharTwo.neg_eq _)
    have hy (x y : ZMod L) : δ (x, y + 1) = δ (x, y) := by
      have H := congrFun h ((x,y + 1),false)
      simp only [zBoundary_apply hL, otherFace, Bool.false_eq_true, ite_false,
        add_sub_cancel_right] at H
      have H' : δ (x, y + 1) = -δ (x, y) := by
        dsimp [δ]
        linear_combination H
      exact H'.trans (CharTwo.neg_eq _)
    have hδ (f : ZMod L × ZMod L) : δ f = δ (0,0) :=
      (periodic_const (fun x => δ (x,f.2)) (fun x => hx x f.2) f.1).trans
        (periodic_const (fun y => δ (0,y)) (hy 0) f.2)
    rcases bit_cases (δ (0,0)) with h0 | h1
    · exact Or.inl (funext fun f => sub_eq_zero.mp ((hδ f).trans h0))
    · refine Or.inr (funext fun f => ?_)
      have h' : t f - s f = 1 := (hδ f).trans h1
      simpa only [Pi.add_apply, Pi.one_apply, add_comm] using sub_eq_iff_eq_add.mp h'
  · rintro (rfl | rfl)
    · rfl
    · exact zBoundary_flip hL s

/-- **Phase-error coset.** The coset of $E$ is the finite set of its shifts by products of face
checks.
The image is a set of distinct masks, not a sum over stabilizer presentations.

Source: [E. Dennis et al., *Topological quantum memory*
(§IV.C, equation (10); §IV.D, equation (20))]
[dennis2002topological]. -/
@[expose] public noncomputable def logicalZCoset {L : ℕ} [NeZero L] (E : Edge L → ZMod 2) :
    Finset (Edge L → ZMod 2) := by
  classical
  exact univ.image (fun s => E + zBoundary s)

private lemma sum_coset_presentations {L : ℕ} [NeZero L] (hL : 2 ≤ L) (E : Edge L → ZMod 2)
    (F : (Edge L → ZMod 2) → ℝ) :
    (∑ s : (ZMod L × ZMod L) → ZMod 2, F (E + zBoundary s)) =
      ∑ W ∈ logicalZCoset E, 2 * F W := by
  classical
  let mapS := fun s => E + zBoundary s
  have hmem (s : (ZMod L × ZMod L) → ZMod 2) : mapS s ∈ logicalZCoset E :=
    mem_image_of_mem _ (mem_univ s)
  calc
    _ = ∑ W ∈ logicalZCoset E, ∑ s ∈ univ.filter (fun s => mapS s = W), F W :=
      (Finset.sum_fiberwise_of_maps_to' (fun s _ => hmem s) F).symm
    _ = _ := by
      apply sum_congr rfl
      intro W hW
      obtain ⟨s, _, rfl⟩ := mem_image.mp hW
      have hpair : univ.filter (fun t => mapS t = E + zBoundary s) = {s, s + 1} := by
        ext t
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mapS,
          add_right_inj, zBoundary_eq_iff hL]
      have hne : s ≠ s + 1 := by
        intro he
        have h0 := congrFun he (0,0)
        change s (0,0) = s (0,0) + 1 at h0
        exact one_ne_zero (add_eq_left.mp h0.symm)
      rw [hpair, sum_insert (by simpa only [mem_singleton] using hne), sum_singleton, two_mul]

/-- **Independent phase-error probability.** For independent phase flips with probability $p$
per edge, the probability of an error mask is the product of the Bernoulli factors $p$ on flipped
edges and $1-p$ otherwise.

Source: [E. Dennis et al., *Topological quantum memory* (§IV.D, equation (12))]
[dennis2002topological]. -/
@[expose] public noncomputable def phaseErrorProbability {L : ℕ} [NeZero L] (p : ℝ)
    (E : Edge L → ZMod 2) : ℝ := ∏ e : Edge L, if E e ≠ 0 then p else 1 - p

/-- If the error mask has weight $w$, its probability is $p^w(1-p)^{2L^2-w}$.

Source: [E. Dennis et al., *Topological quantum memory* (§IV.D, equation (12))]
[dennis2002topological]. -/
public theorem phaseErrorProbability_eq_powers {L : ℕ} [NeZero L] (p : ℝ) (E : Edge L → ZMod 2) :
    let w := (univ.filter (fun e : Edge L => E e ≠ 0)).card
    phaseErrorProbability p E = p ^ w * (1 - p) ^ (2 * L ^ 2 - w) := by
  classical
  dsimp only
  rw [phaseErrorProbability, prod_ite, prod_const, prod_const]
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Edge L))) (fun e => E e ≠ 0)
  rw [card_univ, card_edge] at hc
  congr 2
  omega

/-- **Phase-error coset probability.** The probability of a logical phase-error coset is the
sum of the independent-error probabilities over its distinct masks.

Source: [E. Dennis et al., *Topological quantum memory* (§IV.C, numerator in equation (10))]
[dennis2002topological]. -/
@[expose] public noncomputable def logicalZCosetProbability {L : ℕ} [NeZero L] (p : ℝ)
    (E : Edge L → ZMod 2) : ℝ := ∑ W ∈ logicalZCoset E, phaseErrorProbability p W

/-- **Binary bit sign.** Zero corresponds to $+1$ and one to $-1$.

Source: [E. Dennis et al., *Topological quantum memory* (§IV.D, equations (16) and (24))]
[dennis2002topological]. -/
@[expose] public def bitSign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

private lemma bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [bitSign, CharTwo.add_self_eq_zero]

/-- **Random-bond Ising partition function on the dual torus.** For nonzero side length $L$,
a coupling $K$, and real bond weights $\eta_e$, this is
$\sum_s\exp\bigl(K\sum_e\eta_e s_{f(e)}s_{g(e)}\bigr)$: the outer sum runs over all assignments
of spins $\pm1$ to the $L^2$ faces (bit $0$ as $+1$, bit $1$ as $-1$), the inner one over all
edges, and $f(e)$ and $g(e)$ are the face based at the starting vertex of $e$ and the other
face incident to $e$. Each primal edge supplies one bond, so parallel bonds at side length
two count separately.

Source: [E. Dennis et al., *Topological quantum memory* (§IV.D, equations (20) and (23)–(25))]
[dennis2002topological]. -/
@[expose] public noncomputable def rbimPartition {L : ℕ} [NeZero L] (K : ℝ) (η : Edge L → ℝ) : ℝ :=
  ∑ s : (ZMod L × ZMod L) → ZMod 2,
    Real.exp (K * ∑ e : Edge L, η e * bitSign (s e.1) * bitSign (s (otherFace e)))

/-- For a noise rate $0<p<1/2$, the Nishimori equation fixes the positive temperature
parameter to $K = \tfrac12\log((1-p)/p)$.

Source: derived here from the Nishimori condition in
[E. Dennis et al., *Topological quantum memory* (§IV.D, after equation (23))]
[dennis2002topological]. -/
public theorem nishimori_parameter {p K : ℝ} (hp : 0 < p ∧ p < 1 / 2)
    (hN : Real.exp (-2 * K) = p / (1 - p)) :
    K = (1 / 2) * Real.log ((1 - p) / p) ∧ 0 < K := by
  have hd : 0 < 1 - p := by linarith [hp.2]
  have h : 2 * K = Real.log ((1 - p) / p) := by
    calc
      _ = -Real.log (Real.exp (-2 * K)) := by rw [Real.log_exp]; ring
      _ = _ := by
        rw [hN, Real.log_div hp.1.ne' hd.ne', Real.log_div hd.ne' hp.1.ne']
        ring
  refine ⟨by linarith, ?_⟩
  have hl := Real.log_pos (show 1 < (1 - p) / p by
    apply (lt_div_iff₀ hp.1).2
    linarith [hp.2])
  linarith

private lemma weight_exp {p K : ℝ} (hp : p < 1) (hN : Real.exp (-2 * K) = p / (1 - p))
    (b : ZMod 2) :
    (if b ≠ 0 then p else 1 - p) = ((1 - p) * Real.exp (-K)) * Real.exp (K * bitSign b) := by
  have hpos : 1 - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp)
  by_cases h : b = 0
  · rw [ite_eq_right (not_not.mpr h), bitSign, ite_eq_left h, mul_one, mul_assoc, ← Real.exp_add]
    simp
  · rw [ite_eq_left h, bitSign, ite_eq_right h, mul_neg_one, mul_assoc, ← Real.exp_add,
      show -K + -K = -2 * K by ring, hN]
    field_simp

private lemma weight_square {p K : ℝ} (hp : p < 1) (hN : Real.exp (-2 * K) = p / (1 - p)) :
    ((1 - p) * Real.exp (-K)) ^ 2 = p * (1 - p) := by
  rw [mul_pow, pow_two (Real.exp (-K)), ← Real.exp_add, show -K + -K = -2 * K by ring, hN]
  have hpos : 1 - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp)
  field_simp

private lemma phaseErrorProbability_add_boundary {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {p K : ℝ} (hp : p < 1) (hN : Real.exp (-2 * K) = p / (1 - p))
    (E : Edge L → ZMod 2) (s : (ZMod L × ZMod L) → ZMod 2) :
    phaseErrorProbability p (E + zBoundary s) = (p * (1 - p)) ^ (L ^ 2) *
      Real.exp (K * ∑ e : Edge L, bitSign (E e) * bitSign (s e.1) * bitSign (s (otherFace e))) := by
  rw [phaseErrorProbability]
  simp_rw [weight_exp hp hN]
  rw [prod_mul_distrib, prod_const, card_univ, card_edge, pow_mul, weight_square hp hN,
    ← Real.exp_sum, ← mul_sum]
  simp only [Pi.add_apply, zBoundary_apply hL, bitSign_add, mul_assoc]

/-- **Exact toric-code coset weight on the Nishimori line.** Let $L\ge2$, $0<p<1/2$, and
$e^{-2K}=p/(1-p)$. The probability of the coset of a phase-error mask $E$ equals
$\tfrac12[p(1-p)]^{L^2} Z(K,\eta)$, where $\eta_e=(-1)^{E_e}$ and $Z$ sums the Ising weights of
all spin configurations on the faces. The factor one half counts each global spin-flip pair
once.

Source: [E. Dennis et al., *Topological quantum memory* (§IV.D, equations (12)–(25))]
[dennis2002topological]; the exact normalization is derived here. -/
public theorem logicalZCosetProbability_eq_rbimPartition {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {p K : ℝ} (hp : 0 < p ∧ p < 1 / 2) (hN : Real.exp (-2 * K) = p / (1 - p))
    (E : Edge L → ZMod 2) :
    logicalZCosetProbability p E = (1 / 2) * (p * (1 - p)) ^ (L ^ 2) *
      rbimPartition K (fun e => bitSign (E e)) := by
  have hp' : p < 1 := hp.2.trans (by norm_num)
  have hs := sum_coset_presentations hL E (phaseErrorProbability p)
  simp_rw [phaseErrorProbability_add_boundary hL hp' hN E] at hs
  rw [← mul_sum, ← mul_sum] at hs
  have he : (p * (1 - p)) ^ (L ^ 2) * rbimPartition K (fun e => bitSign (E e)) =
      2 * logicalZCosetProbability p E := hs
  linarith

/-- **Finite likelihood ratios.** Let $L\ge2$, $0<p<1/2$, and $e^{-2K}=p/(1-p)$. Under
independent phase flips of rate $p$, the ratio of the coset probabilities of two masks on the
same toric lattice is the ratio of their Ising partition functions. Taking the second mask to
be the first shifted by a logical loop gives the finite domain-wall comparison.

Source: [E. Dennis et al., *Topological quantum memory* (§IV.E)]
[dennis2002topological]. -/
public theorem logicalZCosetProbability_ratio_eq {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {p K : ℝ} (hp : 0 < p ∧ p < 1 / 2) (hN : Real.exp (-2 * K) = p / (1 - p))
    (E F : Edge L → ZMod 2) :
    logicalZCosetProbability p F / logicalZCosetProbability p E =
      rbimPartition K (fun e => bitSign (F e)) / rbimPartition K (fun e => bitSign (E e)) := by
  have hp' : p < 1 := hp.2.trans (by norm_num)
  rw [logicalZCosetProbability_eq_rbimPartition hL hp hN E,
    logicalZCosetProbability_eq_rbimPartition hL hp hN F]
  apply mul_div_mul_left
  exact ne_of_gt (mul_pos (by norm_num) (pow_pos (mul_pos hp.1 (sub_pos.mpr hp')) _))

/-- **Finite maximum-likelihood ordering.** Let $L\ge2$, $0<p<1/2$, and $e^{-2K}=p/(1-p)$.
Under independent phase flips of rate $p$, two cosets are ordered by probability in exactly the
same way as their Ising partition functions. In particular, this applies to candidate cosets
for a common measured syndrome.

Source: [E. Dennis et al., *Topological quantum memory* (§IV.E, p. 4472; §IV.G, p. 4475)]
[dennis2002topological]. -/
public theorem logicalZCosetProbability_le_iff {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {p K : ℝ} (hp : 0 < p ∧ p < 1 / 2) (hN : Real.exp (-2 * K) = p / (1 - p))
    (E F : Edge L → ZMod 2) :
    logicalZCosetProbability p E ≤ logicalZCosetProbability p F ↔
      rbimPartition K (fun e => bitSign (E e)) ≤ rbimPartition K (fun e => bitSign (F e)) := by
  have hp' : p < 1 := hp.2.trans (by norm_num)
  have hc : 0 < (1 / 2 : ℝ) * (p * (1 - p)) ^ (L ^ 2) :=
    mul_pos (by norm_num) (pow_pos (mul_pos hp.1 (sub_pos.mpr hp')) _)
  rw [logicalZCosetProbability_eq_rbimPartition hL hp hN E,
    logicalZCosetProbability_eq_rbimPartition hL hp hN F]
  exact mul_le_mul_iff_right₀ hc

private lemma rbimPartition_pos {L : ℕ} [NeZero L] (K : ℝ) (η : Edge L → ℝ) :
    0 < rbimPartition K η := by
  unfold rbimPartition
  exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- **Finite domain-wall free-energy difference.** Let $L\ge2$, $0<p<1/2$, and
$e^{-2K}=p/(1-p)$. Under independent phase flips of rate $p$, write $Z_E$ and $Z_F$ for the
partition functions of two error masks. The ratio of the coset probability of $F$ to that of
$E$ is $\exp(-\Delta F)$ with $\Delta F = \log Z_E - \log Z_F$. In particular, $F$ may be
obtained from $E$ by a logical loop. This comparison is at fixed lattice size.

Source: [E. Dennis et al., *Topological quantum memory* (§IV.E, equations (34)–(36))]
[dennis2002topological]. -/
public theorem logicalZCosetProbability_ratio_eq_exp_logDifference {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {p K : ℝ} (hp : 0 < p ∧ p < 1 / 2)
    (hN : Real.exp (-2 * K) = p / (1 - p)) (E F : Edge L → ZMod 2) :
    logicalZCosetProbability p F / logicalZCosetProbability p E =
      Real.exp (-(Real.log (rbimPartition K (fun e => bitSign (E e))) -
        Real.log (rbimPartition K (fun e => bitSign (F e))))) := by
  rw [logicalZCosetProbability_ratio_eq hL hp hN, neg_sub, Real.exp_sub,
    Real.exp_log (rbimPartition_pos _ _), Real.exp_log (rbimPartition_pos _ _)]

end Cslib.CodingTheory.ToricCode
