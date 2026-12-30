/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitStronglyChordalSplitDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Perm
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# HAMILTONIAN CIRCUIT on strongly chordal split graphs belongs to NP

A split graph $G = (K \sqcup I, E)$ with clique $K$ and independent set $I$ is always chordal,
and it is strongly chordal if and only if $I$ and $K$ admit strict linear orderings whose
bipartite adjacency matrix between $I$ and $K$ avoids the $2 \times 2$ configuration
$\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ ($\Gamma$-free ordering):

* **Soundness**: every even cycle of length $2m \ge 6$ without an odd chord in a split graph must
  alternate between $I$ and $K$; taking its $I$-vertex of minimum rank under a $\Gamma$-free
  ordering forces a chord of length $3$ along the cycle.
* **Completeness**: choosing row and column permutations of the $I \times K$ adjacency matrix
  that maximize $\sum_{i, j} M_{i, j} 2^{i + j}$ produces a doubly lexical ordering; if such an
  ordering contains a $\Gamma$ configuration, iterating the rightmost differing column and
  bottommost differing row builds a finite staircase that closes into an even cycle of length
  $2k \ge 6$ with no odd chord.

A certificate for an instance $(n, E)$ is a triple $(V, K, I)$: a cyclic listing $V$ of all $n$
vertices, a list $K$ of pairs $(v, r)$ assigning distinct ranks to the clique vertices, and a list
$I$ of pairs $(v, r)$ assigning distinct ranks to the independent-set vertices. Since a
Hamiltonian graph on $n \ge 3$ vertices has no isolated vertex, $n \le 2 |E|$, so the certificate
has quadratic length in the encoded input. The verifier is a Boolean program on the decoded instance
and certificate, built from list operations that are raw polynomial-time maps
(`Cslib.Complexity.PolynomialEncoding.PolyRaw`). Membership in NP follows from
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`, which decodes the instance and the
certificate, noncanonical binary natural payloads included.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitStronglyChordalSplit

open SimpleGraph
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (polyDecodable_nat polyDecodable_prod polyDecodable_list)
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)
open StronglyChordalSplitHamiltonianPath (HasOddChord IsStronglyChordal)

/-! ### Every split graph is chordal -/

private theorem isChordal_of_isSplitGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (hs : DominatingSetSplitGraphs.IsSplitGraph G) :
    ∀ k, 4 ≤ k → ¬ (cycleGraph k).IsIndContained G := by
  obtain ⟨C, hK, hI⟩ := hs
  intro k hk ⟨f⟩
  have hadj_succ : ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
    intro i hi
    refine f.map_rel_iff.mpr (cycleGraph_adj'.mpr (Or.inr ?_))
    rw [Fin.sub_val_of_le (show (⟨i, by omega⟩ : Fin k) ≤ ⟨i + 1, hi⟩ by simp [Fin.le_def])]
    simp
  have hnot_adj : ∀ a b : ℕ, (ha : a < k) → (hb : b < k) → a + 2 ≤ b → b + 2 ≤ a + k →
      ¬ G.Adj (f ⟨a, ha⟩) (f ⟨b, hb⟩) := by
    intro a b ha hb h1 h2
    rw [f.map_rel_iff, cycleGraph_adj']
    rintro (h | h)
    · rw [Fin.coe_sub_iff_lt.mpr
          (show (⟨a, ha⟩ : Fin k) < ⟨b, hb⟩ by simp [Fin.lt_def]; omega)] at h
      simp at h; omega
    · rw [Fin.sub_val_of_le
          (show (⟨a, ha⟩ : Fin k) ≤ ⟨b, hb⟩ by simp [Fin.le_def]; omega)] at h
      simp at h; omega
  have h01 : G.Adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := hadj_succ 0 (by omega)
  have h12 : G.Adj (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) := hadj_succ 1 (by omega)
  have h23 : G.Adj (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) := hadj_succ 2 (by omega)
  have h02 : ¬ G.Adj (f ⟨0, by omega⟩) (f ⟨2, by omega⟩) :=
    hnot_adj 0 2 (by omega) (by omega) (by omega) (by omega)
  have h13 : ¬ G.Adj (f ⟨1, by omega⟩) (f ⟨3, by omega⟩) :=
    hnot_adj 1 3 (by omega) (by omega) (by omega) (by omega)
  have notBothI : ∀ {u v : Fin n}, G.Adj u v → u ∉ C → v ∈ C := by
    intro u v huv hu
    by_contra hv
    exact hI (Finset.mem_compl.mpr hu) (Finset.mem_compl.mpr hv) huv.ne huv
  have notBothK : ∀ {a b : Fin k}, a ≠ b → ¬ G.Adj (f a) (f b) → f a ∈ C → f b ∉ C := by
    intro a b hab hna ha hb
    exact hna (hK ha hb (f.injective.ne hab))
  by_cases h0 : f ⟨0, by omega⟩ ∈ C
  · have h2 : f ⟨2, by omega⟩ ∉ C := notBothK (by simp [Fin.ext_iff]) h02 h0
    have h1 : f ⟨1, by omega⟩ ∈ C := notBothI h12.symm h2
    have h3 : f ⟨3, by omega⟩ ∈ C := notBothI h23 h2
    exact notBothK (by simp [Fin.ext_iff]) h13 h1 h3
  · have h1 : f ⟨1, by omega⟩ ∈ C := notBothI h01 h0
    have h3 : f ⟨3, by omega⟩ ∉ C := notBothK (by simp [Fin.ext_iff]) h13 h1
    by_cases hk4 : k = 4
    · subst hk4
      have h30 : G.Adj (f ⟨3, by omega⟩) (f ⟨0, by omega⟩) :=
        f.map_rel_iff.mpr (cycleGraph_adj'.mpr (Or.inr (by decide)))
      exact h0 (notBothI h30 h3)
    · have h34 : G.Adj (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) := hadj_succ 3 (by omega)
      have h4 : f ⟨4, by omega⟩ ∈ C := notBothI h34 h3
      have h14 : ¬ G.Adj (f ⟨1, by omega⟩) (f ⟨4, by omega⟩) :=
        hnot_adj 1 4 (by omega) (by omega) (by omega) (by omega)
      exact notBothK (by simp [Fin.ext_iff]) h14 h1 h4

/-! ### Soundness of a Γ-free split ordering -/

private theorem hasOddChord_of_mod_adj {V : Type*} {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (heven : Even c.length) (hlen : 6 ≤ c.length)
    {a b : ℕ} (hpar : a % 2 ≠ b % 2)
    (h1 : b % c.length ≠ (a + 1) % c.length) (h2 : a % c.length ≠ (b + 1) % c.length)
    (hadj : G.Adj (c.getVert (a % c.length)) (c.getVert (b % c.length))) : HasOddChord c := by
  obtain ⟨m, hm⟩ := heven
  set ℓ := c.length
  set d := a % ℓ
  set e := b % ℓ
  have hd_lt : d < ℓ := Nat.mod_lt _ (by omega)
  have he_lt : e < ℓ := Nat.mod_lt _ (by omega)
  have hd_par : d % 2 = a % 2 := by
    have : 2 ∣ ℓ := ⟨m, by omega⟩
    exact Nat.mod_mod_of_dvd a this
  have he_par : e % 2 = b % 2 := by
    have : 2 ∣ ℓ := ⟨m, by omega⟩
    exact Nat.mod_mod_of_dvd b this
  have hde_ne : d ≠ e := fun h => hpar (by omega)
  have h1' : e ≠ (d + 1) % ℓ := by simpa [d, e, Nat.add_mod] using h1
  have h2' : d ≠ (e + 1) % ℓ := by simpa [d, e, Nat.add_mod] using h2
  rcases lt_or_gt_of_ne hde_ne with hlt | hgt
  · refine ⟨d, e, hlt, he_lt, ?_, ?_, ?_, hadj⟩
    · rw [Nat.odd_iff]; omega
    · by_contra hsmall
      have : e = d + 1 := by omega
      apply h1'
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · by_contra hbig
      have : d = 0 ∧ e = ℓ - 1 := by omega
      apply h2'
      rw [this.1, this.2, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
  · refine ⟨e, d, hgt, hd_lt, ?_, ?_, ?_, hadj.symm⟩
    · rw [Nat.odd_iff]; omega
    · by_contra hsmall
      have : d = e + 1 := by omega
      apply h2'
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · by_contra hbig
      have : e = 0 ∧ d = ℓ - 1 := by omega
      apply h1'
      rw [this.1, this.2, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]

private theorem isStronglyChordal_of_gammaFree {n : ℕ} {G : SimpleGraph (Fin n)}
    {C : Finset (Fin n)} (hK : G.IsClique (C : Set (Fin n)))
    (hI : G.IsIndepSet ((Cᶜ : Finset (Fin n)) : Set (Fin n)))
    {rK rI : Fin n → ℕ}
    (hrK : ∀ u ∈ C, ∀ v ∈ C, rK u = rK v → u = v)
    (hrI : ∀ u ∉ C, ∀ v ∉ C, rI u = rI v → u = v)
    (hgamma : ∀ x₁ ∉ C, ∀ x₂ ∉ C, ∀ y₁ ∈ C, ∀ y₂ ∈ C,
      rI x₁ < rI x₂ → rK y₁ < rK y₂ →
      G.Adj x₁ y₁ → G.Adj x₁ y₂ → G.Adj x₂ y₁ → G.Adj x₂ y₂) :
    IsStronglyChordal G := by
  refine ⟨isChordal_of_isSplitGraph ⟨C, hK, hI⟩, fun v c hc heven hlen => ?_⟩
  by_contra hno
  obtain ⟨m, hm⟩ := heven
  set ℓ := c.length
  have hm3 : 3 ≤ m := by omega
  have hℓ : ℓ = 2 * m := by omega
  let w : ℕ → Fin n := fun t => c.getVert (t % ℓ)
  have hw_adj : ∀ t, G.Adj (w t) (w (t + 1)) := by
    intro t
    have hlt : t % ℓ < ℓ := Nat.mod_lt _ (by omega)
    by_cases hlast : t % ℓ + 1 < ℓ
    · have hmod : (t + 1) % ℓ = t % ℓ + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < ℓ by omega), Nat.mod_eq_of_lt hlast]
      simp only [w, hmod]
      exact c.adj_getVert_succ hlt
    · have heq : t % ℓ + 1 = ℓ := by omega
      have hmod : (t + 1) % ℓ = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < ℓ by omega), heq, Nat.mod_self]
      have hw1 : w (t + 1) = c.getVert ℓ := by
        simp only [w, hmod, Walk.getVert_zero]
        exact (Walk.getVert_length c).symm
      rw [hw1, ← heq]
      exact c.adj_getVert_succ hlt
  have hw_inj : ∀ a b, a % ℓ ≠ b % ℓ → w a ≠ w b := by
    intro a b hne heq
    have ha : a % ℓ ≤ ℓ - 1 := by have := Nat.mod_lt a (by omega : 0 < ℓ); omega
    have hb : b % ℓ ≤ ℓ - 1 := by have := Nat.mod_lt b (by omega : 0 < ℓ); omega
    exact hne (hc.getVert_injOn' ha hb heq)
  have hmod_ne : ∀ a r s : ℕ, r < ℓ → s < ℓ → r ≠ s → (a + r) % ℓ ≠ (a + s) % ℓ := by
    intro a r s hr hs hrs h
    have h1 : (a + r) % ℓ = (a % ℓ + r) % ℓ := by rw [Nat.add_mod, Nat.mod_eq_of_lt hr]
    have h2 : (a + s) % ℓ = (a % ℓ + s) % ℓ := by rw [Nat.add_mod, Nat.mod_eq_of_lt hs]
    rw [h1, h2] at h
    have hlt : a % ℓ < ℓ := Nat.mod_lt _ (by omega)
    have reduce : ∀ x, x < 2 * ℓ → x % ℓ = if x < ℓ then x else x - ℓ := by
      intro x hx
      split_ifs with hlt'
      · exact Nat.mod_eq_of_lt hlt'
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [reduce (a % ℓ + r) (by omega), reduce (a % ℓ + s) (by omega)] at h
    split_ifs at h <;> omega
  have hw_no_opp : ∀ a b, a % 2 ≠ b % 2 → b % ℓ ≠ (a + 1) % ℓ → a % ℓ ≠ (b + 1) % ℓ →
      ¬ G.Adj (w a) (w b) := fun a b hpar h1 h2 hadj =>
    hno (hasOddChord_of_mod_adj ⟨m, hm⟩ hlen hpar h1 h2 hadj)
  have hw_not_both_I : ∀ t, w t ∉ C → w (t + 1) ∈ C := by
    intro t ht
    by_contra ht1
    exact hI (Finset.mem_compl.mpr ht) (Finset.mem_compl.mpr ht1) (hw_adj t).ne (hw_adj t)
  have hshift_exists : ∃ s : ℕ, s < 2 ∧ ∀ t, w (2 * t + s) ∉ C ∧ w (2 * t + 1 + s) ∈ C := by
    by_cases hE : ∃ a, a % 2 = 0 ∧ w a ∈ C
    · by_cases hO : ∃ b, b % 2 = 1 ∧ w b ∈ C
      · exfalso
        obtain ⟨a, ha_par, haC⟩ := hE
        obtain ⟨b, hb_par, hbC⟩ := hO
        have hab_mod : a % ℓ ≠ b % ℓ := by
          intro heq
          have : (a % ℓ) % 2 = (b % ℓ) % 2 := congrArg (· % 2) heq
          have h2 : 2 ∣ ℓ := ⟨m, by omega⟩
          rw [Nat.mod_mod_of_dvd _ h2, Nat.mod_mod_of_dvd _ h2] at this
          omega
        have hadj_ab : G.Adj (w a) (w b) := hK haC hbC (hw_inj a b hab_mod)
        have hstep : b % ℓ = (a + 1) % ℓ ∨ a % ℓ = (b + 1) % ℓ := by
          by_contra h
          push Not at h
          exact hw_no_opp a b (by omega) h.1 h.2 hadj_ab
        have kill : ∀ p q, p % 2 ≠ q % 2 → q % ℓ = (p + 1) % ℓ → w p ∈ C → w q ∈ C → False := by
          intro p q hpq hqp hpC hqC
          have hq_eq : w q = w (p + 1) := by simp only [w, hqp]
          have hp3 : w (p + 3) ∉ C := by
            intro hC3
            have hne : p % ℓ ≠ (p + 3) % ℓ := by
              simpa using hmod_ne p 0 3 (by omega) (by omega) (by omega)
            have h1 : (p + 3) % ℓ ≠ (p + 1) % ℓ := hmod_ne p 3 1 (by omega) (by omega) (by omega)
            have h2 : p % ℓ ≠ (p + 3 + 1) % ℓ := by
              simpa [Nat.add_assoc] using hmod_ne p 0 4 (by omega) (by omega) (by omega)
            exact hw_no_opp p (p + 3) (by omega) h1 h2 (hK hpC hC3 (hw_inj p (p + 3) hne))
          have hp4 : w (p + 4) ∉ C := by
            intro hC4
            have hne : (p + 1) % ℓ ≠ (p + 4) % ℓ := hmod_ne p 1 4 (by omega) (by omega) (by omega)
            have h1 : (p + 4) % ℓ ≠ (p + 1 + 1) % ℓ := by
              simpa [Nat.add_assoc] using hmod_ne p 4 2 (by omega) (by omega) (by omega)
            have h2 : (p + 1) % ℓ ≠ (p + 4 + 1) % ℓ := by
              simpa [Nat.add_assoc] using hmod_ne p 1 5 (by omega) (by omega) (by omega)
            exact hw_no_opp (p + 1) (p + 4) (by omega) h1 h2
              (hK (hq_eq ▸ hqC) hC4 (hw_inj (p + 1) (p + 4) hne))
          exact hp4 (hw_not_both_I (p + 3) hp3)
        rcases hstep with h1 | h2
        · exact kill a b (by omega) h1 haC hbC
        · exact kill b a (by omega) h2 hbC haC
      · push Not at hO
        refine ⟨1, by omega, fun t => ?_⟩
        have hI1 : w (2 * t + 1) ∉ C := hO (2 * t + 1) (by omega)
        exact ⟨hI1, hw_not_both_I (2 * t + 1) hI1⟩
    · push Not at hE
      refine ⟨0, by omega, fun t => ?_⟩
      have hI0 : w (2 * t) ∉ C := hE (2 * t) (by omega)
      exact ⟨by simpa using hI0, by simpa using hw_not_both_I (2 * t) hI0⟩
  obtain ⟨s, -, hs⟩ := hshift_exists
  let x : ℕ → Fin n := fun t => w (2 * t + s)
  let y : ℕ → Fin n := fun t => w (2 * t + 1 + s)
  have hxI : ∀ t, x t ∉ C := fun t => (hs t).1
  have hyK : ∀ t, y t ∈ C := fun t => (hs t).2
  have hxy_adj : ∀ t, G.Adj (x t) (y t) := fun t => by
    simpa [x, y, show 2 * t + 1 + s = 2 * t + s + 1 by omega] using hw_adj (2 * t + s)
  have hyx_adj : ∀ t, G.Adj (y t) (x (t + 1)) := fun t => by
    simpa [x, y, show 2 * (t + 1) + s = 2 * t + 1 + s + 1 by omega] using hw_adj (2 * t + 1 + s)
  have h_nonempty : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨t₀, -, ht₀_min⟩ := Finset.exists_min_image Finset.univ (fun t : Fin m => rI (x t.val))
    h_nonempty
  have hmin : ∀ t : ℕ, rI (x t₀.val) ≤ rI (x t) := by
    intro t
    have hmod : x t = x (t % m) := by
      simp only [x, w]
      congr 1
      have hdiv : 2 * t + s = 2 * (t % m) + s + ℓ * (t / m) := by
        have := Nat.div_add_mod t m; rw [hℓ]; linarith
      rw [hdiv, Nat.add_mul_mod_self_left]
    rw [hmod]
    exact ht₀_min ⟨t % m, Nat.mod_lt _ (by omega)⟩ (Finset.mem_univ _)
  have hmod_step : ∀ t : ℕ, x (t + m) = x t := by
    intro t
    simp only [x, w]
    congr 1
    rw [show 2 * (t + m) + s = (2 * t + s) + ℓ by omega, Nat.add_mod_right]
  let yP := y (t₀.val + m - 1)
  let yN := y t₀.val
  have hP_adj : G.Adj (x t₀.val) yP := by
    have h1 := hyx_adj (t₀.val + m - 1)
    rw [show t₀.val + m - 1 + 1 = t₀.val + m by omega, hmod_step] at h1
    exact h1.symm
  have hN_adj : G.Adj (x t₀.val) yN := hxy_adj t₀.val
  have hy_ne : yP ≠ yN := by
    apply hw_inj
    have h1 : 2 * (t₀.val + m - 1) + 1 + s = (2 * t₀.val + 1 + s) + (ℓ - 2) := by omega
    rw [h1]
    simpa using hmod_ne (2 * t₀.val + 1 + s) (ℓ - 2) 0 (by omega) (by omega) (by omega)
  have hrK_ne : rK yP ≠ rK yN := fun h => hy_ne (hrK yP (hyK _) yN (hyK _) h)
  have hno_dist3 : ∀ a, ¬ G.Adj (w a) (w (a + 3)) := by
    intro a
    refine hw_no_opp a (a + 3) (by omega)
      (hmod_ne a 3 1 (by omega) (by omega) (by omega)) ?_
    simpa [Nat.add_assoc] using hmod_ne a 0 4 (by omega) (by omega) (by omega)
  rcases lt_or_gt_of_ne hrK_ne with hlt | hgt
  · let xP := x (t₀.val + m - 1)
    have hxP_ne : x t₀.val ≠ xP := by
      apply hw_inj
      have h1 : 2 * (t₀.val + m - 1) + s = (2 * t₀.val + s) + (ℓ - 2) := by omega
      rw [h1]
      simpa using hmod_ne (2 * t₀.val + s) 0 (ℓ - 2) (by omega) (by omega) (by omega)
    have hrI_lt : rI (x t₀.val) < rI xP :=
      lt_of_le_of_ne (hmin _) (fun h => hxP_ne (hrI _ (hxI _) _ (hxI _) h))
    have hbad : G.Adj xP yN :=
      hgamma _ (hxI _) _ (hxI _) _ (hyK _) _ (hyK _) hrI_lt hlt hP_adj hN_adj (hxy_adj _)
    have heq : yN = w (2 * (t₀.val + m - 1) + s + 3) := by
      simp only [yN, y, w]
      congr 1
      rw [show 2 * (t₀.val + m - 1) + s + 3 = (2 * t₀.val + 1 + s) + ℓ by omega,
        Nat.add_mod_right]
    rw [heq] at hbad
    exact hno_dist3 (2 * (t₀.val + m - 1) + s) hbad
  · let xN := x (t₀.val + 1)
    have hxN_ne : x t₀.val ≠ xN := by
      apply hw_inj
      have h1 : 2 * (t₀.val + 1) + s = (2 * t₀.val + s) + 2 := by omega
      rw [h1]
      simpa using hmod_ne (2 * t₀.val + s) 0 2 (by omega) (by omega) (by omega)
    have hrI_lt : rI (x t₀.val) < rI xN :=
      lt_of_le_of_ne (hmin _) (fun h => hxN_ne (hrI _ (hxI _) _ (hxI _) h))
    have hbad : G.Adj xN yP :=
      hgamma _ (hxI _) _ (hxI _) _ (hyK _) _ (hyK _) hrI_lt hgt hN_adj hP_adj (hyx_adj _).symm
    have heq : xN = w (2 * (t₀.val + m - 1) + 1 + s + 3) := by
      simp only [xN, x, w]
      congr 1
      rw [show 2 * (t₀.val + m - 1) + 1 + s + 3 = (2 * (t₀.val + 1) + s) + ℓ by omega,
        Nat.add_mod_right]
    rw [heq] at hbad
    exact hno_dist3 (2 * (t₀.val + m - 1) + 1 + s) hbad.symm

/-! ### Existence of a doubly lexical ordering -/

private def dloWeight {p q : ℕ} (A : Fin p → Fin q → Bool)
    (π : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)) : ℕ :=
  ∑ i : Fin p, ∑ j : Fin q, if A (π i) (σ j) then 2 ^ (i.val + j.val) else 0

private def rowVal {q : ℕ} (r : Fin q → Bool) : ℕ :=
  ∑ j : Fin q, if r j then 2 ^ j.val else 0

private theorem rowVal_lt_of_last_diff {q : ℕ} {r₁ r₂ : Fin q → Bool} {j₀ : Fin q}
    (h1 : r₁ j₀ = false) (h2 : r₂ j₀ = true)
    (hgt : ∀ j : Fin q, j₀ < j → r₁ j = r₂ j) : rowVal r₁ < rowVal r₂ := by
  let Slt := Finset.univ.filter fun j : Fin q => j < j₀
  let Sge := Finset.univ.filter fun j : Fin q => j₀ < j
  have hsplit : ∀ r : Fin q → Bool,
      rowVal r = (∑ j ∈ Slt, if r j then 2 ^ j.val else 0) +
        (if r j₀ then 2 ^ j₀.val else 0) +
        (∑ j ∈ Sge, if r j then 2 ^ j.val else 0) := by
    intro r
    unfold rowVal
    have hunion : (Finset.univ : Finset (Fin q)) = insert j₀ (Slt ∪ Sge) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and,
        Slt, Sge, true_iff]
      rcases lt_trichotomy j j₀ with h | rfl | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
    have hdisj : Disjoint Slt Sge := Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
      lt_asymm h1 h2
    have hnotmem : j₀ ∉ Slt ∪ Sge := by simp [Slt, Sge]
    rw [hunion, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
    omega
  rw [hsplit r₁, hsplit r₂, h1, h2]
  have hsame : (∑ j ∈ Sge, if r₁ j then 2 ^ j.val else 0) =
      ∑ j ∈ Sge, if r₂ j then 2 ^ j.val else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hgt j (Finset.mem_filter.mp hj).2]
  have hlt_bound : (∑ j ∈ Slt, if r₁ j then 2 ^ j.val else 0) < 2 ^ j₀.val := by
    calc (∑ j ∈ Slt, if r₁ j then 2 ^ j.val else 0)
        ≤ ∑ j ∈ Slt, 2 ^ j.val := Finset.sum_le_sum fun j _ => by split <;> simp
      _ = ∑ t ∈ Slt.image Fin.val, 2 ^ t :=
          (Finset.sum_image (fun a _ b _ h => Fin.ext h)).symm
      _ ≤ ∑ t ∈ Finset.range j₀.val, 2 ^ t := Finset.sum_le_sum_of_subset fun t ht => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      _ < 2 ^ j₀.val := by
          have h := geom_sum_mul_add (1 : ℕ) j₀.val
          norm_num at h
          omega
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

private theorem rowVal_le_of_dloMax {p q : ℕ} {A : Fin p → Fin q → Bool}
    {π : Equiv.Perm (Fin p)} {σ : Equiv.Perm (Fin q)}
    (hmax : ∀ π' σ', dloWeight A π' σ' ≤ dloWeight A π σ)
    {i₁ i₂ : Fin p} (hi : i₁ < i₂) :
    rowVal (fun j => A (π i₁) (σ j)) ≤ rowVal (fun j => A (π i₂) (σ j)) := by
  let M : Fin p → Fin q → Bool := fun i j => A (π i) (σ j)
  have hW : ∀ τ : Equiv.Perm (Fin p),
      dloWeight A (π * τ) σ = ∑ i : Fin p, 2 ^ i.val * rowVal (M (τ i)) := by
    intro τ
    unfold dloWeight rowVal
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (if M (τ i) j then 2 ^ (i.val + j.val) else 0) = _
    split <;> simp [pow_add]
  have hle := hmax (π * Equiv.swap i₁ i₂) σ
  have h1 := hW 1
  have h2 := hW (Equiv.swap i₁ i₂)
  simp only [mul_one, Equiv.Perm.coe_one, id_eq] at h1
  rw [h1, h2] at hle
  let R := Finset.univ.erase i₁ |>.erase i₂
  have hi2 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hi.ne', Finset.mem_univ _⟩
  have hsplit : ∀ f : Fin p → ℕ,
      (∑ i : Fin p, f i) = f i₂ + f i₁ + ∑ i ∈ R, f i := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ _ hi2]
    ac_rfl
  rw [hsplit, hsplit] at hle
  have hrest : (∑ i ∈ R, 2 ^ i.val * rowVal (M (Equiv.swap i₁ i₂ i))) =
      ∑ i ∈ R, 2 ^ i.val * rowVal (M i) := by
    refine Finset.sum_congr rfl fun i hiR => ?_
    have hne2 : i ≠ i₂ := (Finset.mem_erase.mp hiR).1
    have hne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hiR).2).1
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  rw [hrest, Equiv.swap_apply_left, Equiv.swap_apply_right] at hle
  have hpow : 2 ^ i₁.val < 2 ^ i₂.val := Nat.pow_lt_pow_right (by omega) hi
  nlinarith

private theorem exists_dlo {p q : ℕ} (A : Fin p → Fin q → Bool) :
    ∃ (π : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)),
      (∀ i₁ i₂ : Fin p, i₁ < i₂ → ∀ j : Fin q, A (π i₁) (σ j) = true → A (π i₂) (σ j) = false →
        ∃ j' : Fin q, j < j' ∧ A (π i₁) (σ j') = false ∧ A (π i₂) (σ j') = true ∧
          ∀ k : Fin q, j' < k → A (π i₁) (σ k) = A (π i₂) (σ k)) ∧
      (∀ j₁ j₂ : Fin q, j₁ < j₂ → ∀ i : Fin p, A (π i) (σ j₁) = true → A (π i) (σ j₂) = false →
        ∃ i' : Fin p, i < i' ∧ A (π i') (σ j₁) = false ∧ A (π i') (σ j₂) = true ∧
          ∀ k : Fin p, i' < k → A (π k) (σ j₁) = A (π k) (σ j₂)) := by
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin p) × Equiv.Perm (Fin q))).Nonempty :=
    ⟨(1, 1), Finset.mem_univ _⟩
  obtain ⟨⟨π, σ⟩, -, hmax_pair⟩ :=
    Finset.exists_max_image Finset.univ (fun x => dloWeight A x.1 x.2) hne
  have hmax : ∀ π' σ', dloWeight A π' σ' ≤ dloWeight A π σ :=
    fun π' σ' => hmax_pair (π', σ') (Finset.mem_univ _)
  have hrow : ∀ {p' q' : ℕ} (B : Fin p' → Fin q' → Bool)
      (π' : Equiv.Perm (Fin p')) (σ' : Equiv.Perm (Fin q')),
      (∀ π'' σ'', dloWeight B π'' σ'' ≤ dloWeight B π' σ') →
      ∀ i₁ i₂ : Fin p', i₁ < i₂ → ∀ j : Fin q',
        B (π' i₁) (σ' j) = true → B (π' i₂) (σ' j) = false →
        ∃ j' : Fin q', j < j' ∧ B (π' i₁) (σ' j') = false ∧ B (π' i₂) (σ' j') = true ∧
          ∀ k : Fin q', j' < k → B (π' i₁) (σ' k) = B (π' i₂) (σ' k) := by
    intro p' q' B π' σ' hm i₁ i₂ hi j hj1 hj2
    let D := Finset.univ.filter fun k : Fin q' => B (π' i₁) (σ' k) ≠ B (π' i₂) (σ' k)
    have hDne : D.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj1, hj2]⟩⟩
    let j' := D.max' hDne
    have hj'_mem : j' ∈ D := D.max'_mem hDne
    have hj'_diff : B (π' i₁) (σ' j') ≠ B (π' i₂) (σ' j') := (Finset.mem_filter.mp hj'_mem).2
    have hj'_max : ∀ k : Fin q', j' < k → B (π' i₁) (σ' k) = B (π' i₂) (σ' k) := by
      intro k hk
      by_contra hne
      have hkD : k ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      exact not_le_of_gt hk (D.le_max' k hkD)
    have hval_le := rowVal_le_of_dloMax hm hi
    have h1f : B (π' i₁) (σ' j') = false := by
      by_contra h1t
      have h1 : B (π' i₁) (σ' j') = true := by cases h : B (π' i₁) (σ' j') <;> simp_all
      have h2 : B (π' i₂) (σ' j') = false := by cases h : B (π' i₂) (σ' j') <;> simp_all
      have hlt := rowVal_lt_of_last_diff (r₁ := fun k => B (π' i₂) (σ' k))
        (r₂ := fun k => B (π' i₁) (σ' k)) h2 h1 (fun k hk => (hj'_max k hk).symm)
      omega
    have h2t : B (π' i₂) (σ' j') = true := by
      cases h : B (π' i₂) (σ' j') <;> simp_all
    have hlt_j : j < j' := by
      have hle_j : j ≤ j' :=
        D.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj1, hj2]⟩)
      exact lt_of_le_of_ne hle_j (fun heq => by subst heq; simp [hj1] at h1f)
    exact ⟨j', hlt_j, h1f, h2t, hj'_max⟩
  refine ⟨π, σ, hrow A π σ hmax, ?_⟩
  have hT_weight : ∀ σ' π', dloWeight (fun j i => A i j) σ' π' = dloWeight A π' σ' := by
    intro σ' π'
    unfold dloWeight
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Nat.add_comm]
  exact hrow (fun j i => A i j) σ π (fun σ' π' => by rw [hT_weight, hT_weight]; exact hmax π' σ')

/-! ### Completeness: every strongly chordal split graph has a Γ-free ordering -/

private structure Staircase {p q : ℕ} (M : Fin p → Fin q → Bool) (k : ℕ) where
  hk : 2 ≤ k
  r : Fin k → Fin p
  c : Fin k → Fin q
  hr : StrictMono r
  hc : StrictMono c
  rowTail : ∀ t : ℕ, (ht : t + 2 < k) → ∀ j : Fin q, c ⟨t + 2, ht⟩ < j →
    M (r ⟨t, by omega⟩) j = M (r ⟨t + 1, by omega⟩) j
  colTail : ∀ t : ℕ, (ht : t + 2 < k) → ∀ i : Fin p, r ⟨t + 2, ht⟩ < i →
    M i (c ⟨t, by omega⟩) = M i (c ⟨t + 1, by omega⟩)
  entry : ∀ a b : Fin k, ¬ (a.val = k - 1 ∧ b.val = k - 1) →
    (M (r a) (c b) = true ↔ (a.val = 0 ∧ b.val = 0) ∨ a.val + 1 = b.val ∨ b.val + 1 = a.val)

private theorem staircase_extend {p q : ℕ} {M : Fin p → Fin q → Bool}
    (hrow : ∀ i₁ i₂ : Fin p, i₁ < i₂ → ∀ j : Fin q, M i₁ j = true → M i₂ j = false →
      ∃ j' : Fin q, j < j' ∧ M i₁ j' = false ∧ M i₂ j' = true ∧
        ∀ k : Fin q, j' < k → M i₁ k = M i₂ k)
    (hcol : ∀ j₁ j₂ : Fin q, j₁ < j₂ → ∀ i : Fin p, M i j₁ = true → M i j₂ = false →
      ∃ i' : Fin p, i < i' ∧ M i' j₁ = false ∧ M i' j₂ = true ∧
        ∀ k : Fin p, i' < k → M k j₁ = M k j₂)
    {k : ℕ} (S : Staircase M k)
    (hopen :
      M (S.r ⟨k - 1, by have := S.hk; omega⟩) (S.c ⟨k - 1, by have := S.hk; omega⟩) = false) :
    Nonempty (Staircase M (k + 1)) := by
  have hk := S.hk
  have h1 : M (S.r ⟨k - 2, by omega⟩) (S.c ⟨k - 1, by omega⟩) = true :=
    (S.entry ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ (by simp; omega)).mpr
      (Or.inr (Or.inl (by simp; omega)))
  have h2 : M (S.r ⟨k - 1, by omega⟩) (S.c ⟨k - 2, by omega⟩) = true :=
    (S.entry ⟨k - 1, by omega⟩ ⟨k - 2, by omega⟩ (by simp; omega)).mpr
      (Or.inr (Or.inr (by simp; omega)))
  obtain ⟨c_new, hc_gt, hc_f, hc_t, hc_tail⟩ :=
    hrow _ _ (S.hr (show (⟨k - 2, by omega⟩ : Fin k) < ⟨k - 1, by omega⟩ by simp; omega)) _ h1 hopen
  obtain ⟨r_new, hr_gt, hr_f, hr_t, hr_tail⟩ :=
    hcol _ _ (S.hc (show (⟨k - 2, by omega⟩ : Fin k) < ⟨k - 1, by omega⟩ by simp; omega)) _ h2 hopen
  have hcol_zero : ∀ a : ℕ, (ha : a ≤ k - 2) → M (S.r ⟨a, by omega⟩) c_new = false := by
    intro a ha
    have hdown : ∀ d : ℕ, d ≤ k - 2 → M (S.r ⟨k - 2 - d, by omega⟩) c_new = false := by
      intro d
      induction d with
      | zero => intro _; simpa using hc_f
      | succ d ih =>
        intro hd
        have hlt : S.c ⟨k - 2 - (d + 1) + 2, by omega⟩ < c_new := by
          have hle : S.c ⟨k - 2 - (d + 1) + 2, by omega⟩ ≤ S.c ⟨k - 1, by omega⟩ :=
            S.hc.monotone (show (⟨k - 2 - (d + 1) + 2, by omega⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ by
              simp; omega)
          exact lt_of_le_of_lt hle hc_gt
        rw [S.rowTail (k - 2 - (d + 1)) (by omega) c_new hlt]
        have heq : k - 2 - (d + 1) + 1 = k - 2 - d := by omega
        simpa [heq] using ih (by omega)
    have := hdown (k - 2 - a) (by omega)
    have heq : k - 2 - (k - 2 - a) = a := by omega
    simpa [heq] using this
  have hrow_zero : ∀ b : ℕ, (hb : b ≤ k - 2) → M r_new (S.c ⟨b, by omega⟩) = false := by
    intro b hb
    have hdown : ∀ d : ℕ, d ≤ k - 2 → M r_new (S.c ⟨k - 2 - d, by omega⟩) = false := by
      intro d
      induction d with
      | zero => intro _; simpa using hr_f
      | succ d ih =>
        intro hd
        have hlt : S.r ⟨k - 2 - (d + 1) + 2, by omega⟩ < r_new := by
          have hle : S.r ⟨k - 2 - (d + 1) + 2, by omega⟩ ≤ S.r ⟨k - 1, by omega⟩ :=
            S.hr.monotone (show (⟨k - 2 - (d + 1) + 2, by omega⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ by
              simp; omega)
          exact lt_of_le_of_lt hle hr_gt
        rw [S.colTail (k - 2 - (d + 1)) (by omega) r_new hlt]
        have heq : k - 2 - (d + 1) + 1 = k - 2 - d := by omega
        simpa [heq] using ih (by omega)
    have := hdown (k - 2 - b) (by omega)
    have heq : k - 2 - (k - 2 - b) = b := by omega
    simpa [heq] using this
  let r' : Fin (k + 1) → Fin p := fun a => if ha : a.val < k then S.r ⟨a.val, ha⟩ else r_new
  let c' : Fin (k + 1) → Fin q := fun b => if hb : b.val < k then S.c ⟨b.val, hb⟩ else c_new
  refine ⟨⟨by omega, r', c', ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b hab
    simp only [r']
    split_ifs with ha hb
    · exact S.hr hab
    · have hle : S.r ⟨a.val, ha⟩ ≤ S.r ⟨k - 1, by omega⟩ :=
        S.hr.monotone (show (⟨a.val, ha⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ by simp; omega)
      exact lt_of_le_of_lt hle hr_gt
    · omega
    · omega
  · intro a b hab
    simp only [c']
    split_ifs with ha hb
    · exact S.hc hab
    · have hle : S.c ⟨a.val, ha⟩ ≤ S.c ⟨k - 1, by omega⟩ :=
        S.hc.monotone (show (⟨a.val, ha⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ by simp; omega)
      exact lt_of_le_of_lt hle hc_gt
    · omega
    · omega
  · intro t ht j hj
    by_cases ht' : t + 2 < k
    · have hc2 : c' ⟨t + 2, ht⟩ = S.c ⟨t + 2, ht'⟩ := by simp [c', ht']
      rw [hc2] at hj
      have hr0 : r' ⟨t, by omega⟩ = S.r ⟨t, by omega⟩ := by simp [r', show t < k by omega]
      have hr1 : r' ⟨t + 1, by omega⟩ = S.r ⟨t + 1, by omega⟩ := by
        simp [r', show t + 1 < k by omega]
      rw [hr0, hr1]
      exact S.rowTail t ht' j hj
    · have hteq : t = k - 2 := by omega
      subst hteq
      have hc2 : c' ⟨k - 2 + 2, ht⟩ = c_new := by
        simp [c', show ¬ (k - 2 + 2 < k) by omega]
      rw [hc2] at hj
      have hr0 : r' ⟨k - 2, by omega⟩ = S.r ⟨k - 2, by omega⟩ := by
        simp [r', show k - 2 < k by omega]
      have hr1 : r' ⟨k - 2 + 1, by omega⟩ = S.r ⟨k - 1, by omega⟩ := by
        dsimp only [r']
        rw [dite_eq_left (by omega)]
        congr 1; apply Fin.ext; simp; omega
      rw [hr0, hr1]
      exact hc_tail j hj
  · intro t ht i hi
    by_cases ht' : t + 2 < k
    · have hr2 : r' ⟨t + 2, ht⟩ = S.r ⟨t + 2, ht'⟩ := by simp [r', ht']
      rw [hr2] at hi
      have hc0 : c' ⟨t, by omega⟩ = S.c ⟨t, by omega⟩ := by simp [c', show t < k by omega]
      have hc1 : c' ⟨t + 1, by omega⟩ = S.c ⟨t + 1, by omega⟩ := by
        simp [c', show t + 1 < k by omega]
      rw [hc0, hc1]
      exact S.colTail t ht' i hi
    · have hteq : t = k - 2 := by omega
      subst hteq
      have hr2 : r' ⟨k - 2 + 2, ht⟩ = r_new := by
        simp [r', show ¬ (k - 2 + 2 < k) by omega]
      rw [hr2] at hi
      have hc0 : c' ⟨k - 2, by omega⟩ = S.c ⟨k - 2, by omega⟩ := by
        simp [c', show k - 2 < k by omega]
      have hc1 : c' ⟨k - 2 + 1, by omega⟩ = S.c ⟨k - 1, by omega⟩ := by
        dsimp only [c']
        rw [dite_eq_left (by omega)]
        congr 1; apply Fin.ext; simp; omega
      rw [hc0, hc1]
      exact hr_tail i hi
  · intro a b hab
    by_cases ha : a.val < k
    · by_cases hb : b.val < k
      · simp only [r', c', ha, hb, ↓reduceDIte]
        by_cases hlast : a.val = k - 1 ∧ b.val = k - 1
        · have ha' : (⟨a.val, ha⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hlast.1
          have hb' : (⟨b.val, hb⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hlast.2
          rw [ha', hb', hopen]
          simp [hlast.1, hlast.2]; omega
        · exact S.entry ⟨a.val, ha⟩ ⟨b.val, hb⟩ hlast
      · have hbe : b.val = k := by omega
        simp only [r', c', ha, hb, ↓reduceDIte]
        by_cases ha1 : a.val = k - 1
        · have ha' : (⟨a.val, ha⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext ha1
          rw [ha', hc_t]
          simp; omega
        · rw [hcol_zero a.val (by omega)]
          simp; omega
    · have hae : a.val = k := by omega
      have hb : b.val < k := by omega
      simp only [r', c', ha, hb, ↓reduceDIte]
      by_cases hb1 : b.val = k - 1
      · have hb' : (⟨b.val, hb⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hb1
        rw [hb', hr_t]
        simp; omega
      · rw [hrow_zero b.val (by omega)]
        simp; omega

private theorem no_odd_chord_of_closed_staircase {n p q : ℕ} {G : SimpleGraph (Fin n)}
    {C : Finset (Fin n)} (eI : Fin p ≃ {v : Fin n // v ∉ C}) (eK : Fin q ≃ {v : Fin n // v ∈ C})
    {M : Fin p → Fin q → Bool}
    (hM : ∀ i j, M i j = true ↔ G.Adj (eI i).val (eK j).val)
    {k : ℕ} (hk3 : 3 ≤ k) (S : Staircase M k)
    (hclosed : M (S.r ⟨k - 1, by omega⟩) (S.c ⟨k - 1, by omega⟩) = true) :
    ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ Even c.length ∧ 6 ≤ c.length ∧ ¬ HasOddChord c := by
  have hklt : k - 1 < k := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hk3) Nat.one_pos
  have hall : ∀ a b : Fin k, M (S.r a) (S.c b) = true ↔
      (a.val = 0 ∧ b.val = 0) ∨ (a.val = k - 1 ∧ b.val = k - 1) ∨
        a.val + 1 = b.val ∨ b.val + 1 = a.val := by
    intro a b
    by_cases hlast : a.val = k - 1 ∧ b.val = k - 1
    · have ha : a = ⟨k - 1, hklt⟩ := Fin.ext hlast.1
      have hb : b = ⟨k - 1, hklt⟩ := Fin.ext hlast.2
      rw [ha, hb]
      simp [hclosed]
    · rw [S.entry a b hlast]
      simp [hlast]
  let m := 2 * k - 3
  have hm3 : m + 3 = 2 * k := by omega
  let idx : Fin (m + 3) → Fin k := fun t =>
    if h : t.val < k then ⟨t.val, h⟩ else ⟨2 * k - 1 - t.val, by omega⟩
  have hidx_val : ∀ t : Fin (m + 3),
      (idx t).val = if t.val < k then t.val else 2 * k - 1 - t.val := by
    intro t; dsimp only [idx]; split_ifs <;> rfl
  let u : Fin (m + 3) → Fin n := fun t =>
    if t.val % 2 = 0 then (eI (S.r (idx t))).val else (eK (S.c (idx t))).val
  have hu_inj : Function.Injective u := by
    intro a b hab
    by_cases hpa : a.val % 2 = 0 <;> by_cases hpb : b.val % 2 = 0
    · simp only [u, hpa, hpb, ↓reduceIte] at hab
      have hidx : idx a = idx b := S.hr.injective (eI.injective (Subtype.ext hab))
      have hv : (idx a).val = (idx b).val := congrArg Fin.val hidx
      rw [hidx_val a, hidx_val b] at hv
      split_ifs at hv <;> apply Fin.ext <;> omega
    · simp only [u, hpa, hpb, ↓reduceIte] at hab
      exact absurd (hab ▸ (eK (S.c (idx b))).property) (eI (S.r (idx a))).property
    · simp only [u, hpa, hpb, ↓reduceIte] at hab
      exact absurd (hab.symm ▸ (eK (S.c (idx a))).property) (eI (S.r (idx b))).property
    · simp only [u, hpa, hpb, ↓reduceIte] at hab
      have hidx : idx a = idx b := S.hc.injective (eK.injective (Subtype.ext hab))
      have hv : (idx a).val = (idx b).val := congrArg Fin.val hidx
      rw [hidx_val a, hidx_val b] at hv
      split_ifs at hv <;> apply Fin.ext <;> omega
  have hu_opp_adj : ∀ a b : Fin (m + 3), a.val % 2 ≠ b.val % 2 →
      (G.Adj (u a) (u b) ↔
        ((idx a).val = 0 ∧ (idx b).val = 0) ∨ ((idx a).val = k - 1 ∧ (idx b).val = k - 1) ∨
          (idx a).val + 1 = (idx b).val ∨ (idx b).val + 1 = (idx a).val) := by
    intro a b hpar
    by_cases ha : a.val % 2 = 0
    · have hb : b.val % 2 ≠ 0 := by omega
      simp only [u, ha, hb, ↓reduceIte, ← hM, hall]
    · have hb : b.val % 2 = 0 := by omega
      simp only [u, ha, hb, ↓reduceIte]
      rw [G.adj_comm, ← hM, hall]
      tauto
  have hstep : ∀ a b : Fin (m + 3), (b - a).val = 1 → G.Adj (u a) (u b) := by
    intro a b hba
    have hcase : b.val = a.val + 1 ∨ (a.val = 2 * k - 1 ∧ b.val = 0) := by
      rcases lt_or_ge b a with hlt | hge
      · rw [Fin.coe_sub_iff_lt.mpr hlt] at hba; omega
      · rw [Fin.sub_val_of_le hge] at hba; omega
    have hpar : a.val % 2 ≠ b.val % 2 := by omega
    rw [hu_opp_adj a b hpar, hidx_val a, hidx_val b]
    rcases hcase with h1 | ⟨h1, h2⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
  let hom : cycleGraph (m + 3) →g G :=
    ⟨u, fun {a b} hab => (cycleGraph_adj'.mp hab).elim (fun h => (hstep b a h).symm) (hstep a b)⟩
  let c := (cycleGraph.cycle m).map hom
  refine ⟨u 0, c, cycleGraph.isCycle_cycle.map hu_inj,
    ⟨k, by simp [c, hm3]; omega⟩, by simp [c, hm3]; omega, ?_⟩
  rintro ⟨i, j, hij, hj, hodd, h3, hclose, hadj⟩
  simp only [c, Walk.length_map, cycleGraph.length_cycle, Walk.getVert_map] at hj hclose hadj
  set a := (cycleGraph.cycle m).getVert i
  set b := (cycleGraph.cycle m).getVert j
  have ha_val : a.val = (m + 3 - i) % (m + 3) :=
    congrArg Fin.val (cycleGraph.getVert_cycle (by omega))
  have hb_val : b.val = (m + 3 - j) % (m + 3) :=
    congrArg Fin.val (cycleGraph.getVert_cycle (by omega))
  have ha_eq : a.val = if i = 0 then 0 else 2 * k - i := by
    rw [ha_val, hm3]
    split_ifs with hi
    · subst hi; simp
    · exact Nat.mod_eq_of_lt (by omega)
  have hb_eq : b.val = 2 * k - j := by
    rw [hb_val, hm3]
    exact Nat.mod_eq_of_lt (by omega)
  have hpar : a.val % 2 ≠ b.val % 2 := by
    rw [Nat.odd_iff] at hodd
    split_ifs at ha_eq <;> omega
  have hadj' := (hu_opp_adj a b hpar).mp hadj
  rw [hidx_val a, hidx_val b] at hadj'
  split_ifs at ha_eq hadj' <;> omega

private theorem exists_gammaFree_of_isStronglyChordal {n : ℕ} {G : SimpleGraph (Fin n)}
    (C : Finset (Fin n)) (hsc : IsStronglyChordal G) :
    ∃ (p q : ℕ) (eI : Fin p ≃ {v : Fin n // v ∉ C}) (eK : Fin q ≃ {v : Fin n // v ∈ C}),
      ∀ i₁ i₂ : Fin p, i₁ < i₂ → ∀ j₁ j₂ : Fin q, j₁ < j₂ →
        G.Adj (eI i₁).val (eK j₁).val → G.Adj (eI i₁).val (eK j₂).val →
        G.Adj (eI i₂).val (eK j₁).val → G.Adj (eI i₂).val (eK j₂).val := by
  classical
  let p := Fintype.card {v : Fin n // v ∉ C}
  let q := Fintype.card {v : Fin n // v ∈ C}
  let fI : Fin p ≃ {v : Fin n // v ∉ C} := (Fintype.equivFin _).symm
  let fK : Fin q ≃ {v : Fin n // v ∈ C} := (Fintype.equivFin _).symm
  let A : Fin p → Fin q → Bool := fun i j => decide (G.Adj (fI i).val (fK j).val)
  obtain ⟨π, σ, hrow, hcol⟩ := exists_dlo A
  let eI : Fin p ≃ {v : Fin n // v ∉ C} := π.trans fI
  let eK : Fin q ≃ {v : Fin n // v ∈ C} := σ.trans fK
  let M : Fin p → Fin q → Bool := fun i j => A (π i) (σ j)
  have hM : ∀ i j, M i j = true ↔ G.Adj (eI i).val (eK j).val := fun i j => by
    simp [M, A, eI, eK]
  refine ⟨p, q, eI, eK, fun i₁ i₂ hi j₁ j₂ hj h11 h12 h21 => ?_⟩
  by_contra h22
  have hM11 : M i₁ j₁ = true := (hM _ _).mpr h11
  have hM12 : M i₁ j₂ = true := (hM _ _).mpr h12
  have hM21 : M i₂ j₁ = true := (hM _ _).mpr h21
  have hM22 : M i₂ j₂ = false := by cases h : M i₂ j₂ <;> simp_all
  let S0 : Staircase M 2 := {
    hk := le_rfl
    r := fun a => if a.val = 0 then i₁ else i₂
    c := fun b => if b.val = 0 then j₁ else j₂
    hr := fun a b hab => by
      have ha : a.val = 0 := by omega
      have hb : b.val = 1 := by omega
      simpa [ha, hb] using hi
    hc := fun a b hab => by
      have ha : a.val = 0 := by omega
      have hb : b.val = 1 := by omega
      simpa [ha, hb] using hj
    rowTail := fun _ ht => by omega
    colTail := fun _ ht => by omega
    entry := fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp_all
  }
  have hclose : ∀ d k (S : Staircase M k), p - k ≤ d →
      (k = 2 → M (S.r ⟨1, by have := S.hk; omega⟩) (S.c ⟨1, by have := S.hk; omega⟩) = false) →
      False := by
    intro d
    induction d with
    | zero =>
      intro k S hpk hk2
      have hk_le : k ≤ p := by
        simpa using Fintype.card_le_of_injective S.r S.hr.injective
      have hk_eq : k = p := by omega
      by_cases hlast :
          M (S.r ⟨k - 1, by have := S.hk; omega⟩) (S.c ⟨k - 1, by have := S.hk; omega⟩) = true
      · have hk3 : 3 ≤ k := by
          by_contra hlt
          have h2 : k = 2 := by have := S.hk; omega
          subst h2
          have hfalse := hk2 rfl
          have htrue : M (S.r ⟨1, by omega⟩) (S.c ⟨1, by omega⟩) = true := hlast
          rw [hfalse] at htrue
          contradiction
        obtain ⟨v, c, hc, hev, h6, hno⟩ :=
          no_odd_chord_of_closed_staircase eI eK hM hk3 S hlast
        exact hno (hsc.2 v c hc hev h6)
      · have hopen : M (S.r ⟨k - 1, by have := S.hk; omega⟩)
            (S.c ⟨k - 1, by have := S.hk; omega⟩) = false := by
          cases h :
              M (S.r ⟨k - 1, by have := S.hk; omega⟩) (S.c ⟨k - 1, by have := S.hk; omega⟩) <;>
            simp_all
        obtain ⟨S'⟩ := staircase_extend hrow hcol S hopen
        have hk1_le : k + 1 ≤ p := by
          simpa using Fintype.card_le_of_injective S'.r S'.hr.injective
        omega
    | succ d ih =>
      intro k S hpk hk2
      by_cases hlast :
          M (S.r ⟨k - 1, by have := S.hk; omega⟩) (S.c ⟨k - 1, by have := S.hk; omega⟩) = true
      · have hk3 : 3 ≤ k := by
          by_contra hlt
          have h2 : k = 2 := by have := S.hk; omega
          subst h2
          have hfalse := hk2 rfl
          have htrue : M (S.r ⟨1, by omega⟩) (S.c ⟨1, by omega⟩) = true := hlast
          rw [hfalse] at htrue
          contradiction
        obtain ⟨v, c, hc, hev, h6, hno⟩ :=
          no_odd_chord_of_closed_staircase eI eK hM hk3 S hlast
        exact hno (hsc.2 v c hc hev h6)
      · have hopen : M (S.r ⟨k - 1, by have := S.hk; omega⟩)
            (S.c ⟨k - 1, by have := S.hk; omega⟩) = false := by
          cases h :
              M (S.r ⟨k - 1, by have := S.hk; omega⟩) (S.c ⟨k - 1, by have := S.hk; omega⟩) <;>
            simp_all
        obtain ⟨S'⟩ := staircase_extend hrow hcol S hopen
        exact ih (k + 1) S' (by omega) (fun h => by have := S.hk; omega)
  exact hclose (p - 2) 2 S0 le_rfl (fun _ => hM22)

/-! ### Decoded verifier check -/

private abbrev Edges := List (ℕ × ℕ)
private abbrev Ranked := List (ℕ × ℕ)
private abbrev Certificate := List ℕ × Ranked × Ranked

private def adj (E : Edges) (u v : ℕ) : Bool :=
  decide (u ≠ v) && (decide ((u, v) ∈ E) || decide ((v, u) ∈ E))

private theorem adj_iff {n : ℕ} {E : Edges} (a b : Fin n) :
    adj E a.val b.val = true ↔ (Graph (n, E)).Adj a b := by
  change _ ↔ a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)
  simp [adj, Fin.ext_iff]

private def edgeOk (n : ℕ) (E : Edges) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && decide (e.1 ≠ e.2) && decide ((e.2, e.1) ∉ E)

private def cliquePairOk (E : Edges) (p q : ℕ × ℕ) : Bool :=
  (decide (p.1 = q.1) == decide (p.2 = q.2)) && (decide (p.1 = q.1) || adj E p.1 q.1)

private def indepPairOk (E : Edges) (p q : ℕ × ℕ) : Bool :=
  (decide (p.1 = q.1) == decide (p.2 = q.2)) && !adj E p.1 q.1

private def gammaOk (E : Edges) (a b c d : ℕ × ℕ) : Bool :=
  !(decide (a.2 < b.2) && decide (c.2 < d.2) && adj E a.1 c.1 && adj E a.1 d.1 &&
    adj E b.1 c.1 && !adj E b.1 d.1)

private def check (i : HamiltonianCycleUndirectedInstance) (c : Certificate) : Bool :=
  let (n, E) := i
  let (V, K, I) := c
  decide (2 < n) && decide E.Nodup && E.all (edgeOk n E) &&
    decide (V.length = n) && decide V.Nodup && V.all (fun v => decide (v < n)) &&
    (V.zip (V.tail ++ [V.headD 0])).all (fun p => adj E p.1 p.2) &&
    K.all (fun p => decide (p.1 < n)) && I.all (fun p => decide (p.1 < n)) &&
    V.all (fun v => K.any (fun p => decide (p.1 = v)) || I.any (fun p => decide (p.1 = v))) &&
    K.all (fun p => I.all (fun q => decide (p.1 ≠ q.1))) &&
    K.all (fun p => K.all (cliquePairOk E p)) &&
    I.all (fun p => I.all (indepPairOk E p)) &&
    I.all (fun a => I.all (fun b => K.all (fun c => K.all (gammaOk E a b c))))

attribute [local fun_prop] PolyRaw.tail PolyRaw.zip in
private theorem polyRaw_check :
    PolyRaw fun z : HamiltonianCycleUndirectedInstance × Certificate => check z.1 z.2 := by
  unfold check edgeOk cliquePairOk indepPairOk gammaOk adj
  simp only [← List.dedup_eq_self, Bool.beq_eq_decide_eq, ne_eq, decide_not]
  fun_prop

private theorem check_sound {i : HamiltonianCycleUndirectedInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  classical
  obtain ⟨n, E⟩ := i
  obtain ⟨V, K, I⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hEnd⟩, hEok⟩, hVlen⟩, hVnd⟩, hVlt⟩, hVtour⟩, hKlt⟩, hIlt⟩, hVcov⟩,
    hKI⟩, hKpair⟩, hIpair⟩, hGamma⟩ := h
  have hwf_base : HamiltonianCycleUndirected.WellFormed (n, E) := by
    refine ⟨by omega, hEnd, fun e he => ?_⟩
    have h1 := hEok e he
    simp only [edgeOk, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
  have hVperm : V.Perm (List.range n) :=
    (hVnd.subperm fun a ha => List.mem_range.mpr (hVlt a ha)).perm_of_length_le (by simp [hVlen])
  have hallV : ∀ v : Fin n, v.val ∈ V := fun v => hVperm.mem_iff.mpr (List.mem_range.mpr v.isLt)
  -- Split partition and rank maps
  let C : Finset (Fin n) := Finset.univ.filter fun v => ∃ r, (v.val, r) ∈ K
  have hmemC : ∀ v : Fin n, v ∈ C ↔ ∃ r, (v.val, r) ∈ K := fun v => by simp [C]
  have hmemI : ∀ v : Fin n, v ∉ C ↔ ∃ r, (v.val, r) ∈ I := by
    intro v
    rw [hmemC]
    constructor
    · intro hnotK
      have hc := hVcov v.val (hallV v)
      simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨u, r⟩, hmem, hu⟩ | ⟨⟨u, r⟩, hmem, hu⟩
      · exact absurd ⟨r, hu ▸ hmem⟩ hnotK
      · exact ⟨r, hu ▸ hmem⟩
    · rintro ⟨r, hrI⟩ ⟨r', hrK⟩
      exact hKI (v.val, r') hrK (v.val, r) hrI rfl
  have hKclique : (Graph (n, E)).IsClique (C : Set (Fin n)) := by
    intro u hu v hv huv
    obtain ⟨ru, hru⟩ := (hmemC u).mp hu
    obtain ⟨rv, hrv⟩ := (hmemC v).mp hv
    have hp := hKpair (u.val, ru) hru (v.val, rv) hrv
    simp only [cliquePairOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
    rcases hp.2 with heq | hadj
    · exact absurd (Fin.ext heq) huv
    · exact (adj_iff u v).mp hadj
  have hIindep : (Graph (n, E)).IsIndepSet ((Cᶜ : Finset (Fin n)) : Set (Fin n)) := by
    intro u hu v hv _ hadj
    obtain ⟨ru, hru⟩ := (hmemI u).mp (Finset.mem_compl.mp hu)
    obtain ⟨rv, hrv⟩ := (hmemI v).mp (Finset.mem_compl.mp hv)
    have hp := hIpair (u.val, ru) hru (v.val, rv) hrv
    simp only [indepPairOk, Bool.and_eq_true, Bool.not_eq_true'] at hp
    have := (adj_iff u v).mpr hadj
    simp [hp.2] at this
  let rK : Fin n → ℕ := fun v => if h : ∃ r, (v.val, r) ∈ K then h.choose else 0
  let rI : Fin n → ℕ := fun v => if h : ∃ r, (v.val, r) ∈ I then h.choose else 0
  have hrK_mem : ∀ v ∈ C, (v.val, rK v) ∈ K := fun v hv => by
    have h := (hmemC v).mp hv
    simp only [rK, h, ↓reduceDIte]
    exact h.choose_spec
  have hrI_mem : ∀ v ∉ C, (v.val, rI v) ∈ I := fun v hv => by
    have h := (hmemI v).mp hv
    simp only [rI, h, ↓reduceDIte]
    exact h.choose_spec
  have hrK_inj : ∀ u ∈ C, ∀ v ∈ C, rK u = rK v → u = v := by
    intro u hu v hv heq
    have hp := hKpair (u.val, rK u) (hrK_mem u hu) (v.val, rK v) (hrK_mem v hv)
    simp only [cliquePairOk, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at hp
    exact Fin.ext (hp.1.mpr heq)
  have hrI_inj : ∀ u ∉ C, ∀ v ∉ C, rI u = rI v → u = v := by
    intro u hu v hv heq
    have hp := hIpair (u.val, rI u) (hrI_mem u hu) (v.val, rI v) (hrI_mem v hv)
    simp only [indepPairOk, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at hp
    exact Fin.ext (hp.1.mpr heq)
  have hGfree : ∀ x₁ ∉ C, ∀ x₂ ∉ C, ∀ y₁ ∈ C, ∀ y₂ ∈ C,
      rI x₁ < rI x₂ → rK y₁ < rK y₂ →
      (Graph (n, E)).Adj x₁ y₁ → (Graph (n, E)).Adj x₁ y₂ → (Graph (n, E)).Adj x₂ y₁ →
      (Graph (n, E)).Adj x₂ y₂ := by
    intro x₁ hx1 x₂ hx2 y₁ hy1 y₂ hy2 hr1 hr2 h11 h12 h21
    have hg := hGamma _ (hrI_mem x₁ hx1) _ (hrI_mem x₂ hx2) _ (hrK_mem y₁ hy1) _ (hrK_mem y₂ hy2)
    simp only [gammaOk, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      Bool.not_eq_false', not_lt] at hg
    have h11' := (adj_iff x₁ y₁).mpr h11
    have h12' := (adj_iff x₁ y₂).mpr h12
    have h21' := (adj_iff x₂ y₁).mpr h21
    rw [← adj_iff x₂ y₂]
    rcases hg with ((((h | h) | h) | h) | h) | h
    · omega
    · omega
    · simp [h11'] at h
    · simp [h12'] at h
    · simp [h21'] at h
    · exact h
  have hsc : IsStronglyChordal (Graph (n, E)) :=
    isStronglyChordal_of_gammaFree hKclique hIindep hrK_inj hrI_inj hGfree
  -- Hamiltonian cycle from V
  have hham : (Graph (n, E)).IsHamiltonian := by
    cases V with
    | nil => simp at hVlen; omega
    | cons v₀ Vs =>
      let L : List (Fin n) := (v₀ :: Vs).pmap (fun a ha => ⟨a, ha⟩) hVlt
      have hLmap : L.map Fin.val = v₀ :: Vs := by unfold L; rw [List.map_pmap]; simp
      have hLlen : L.length = n := by rw [← List.length_map (f := Fin.val), hLmap]; exact hVlen
      have hLnd : L.Nodup := List.Nodup.of_map Fin.val (hLmap ▸ hVnd)
      cases hL : L with
      | nil => simp [hL] at hLlen; omega
      | cons a rest =>
        have hchain_nat : (v₀ :: Vs ++ [v₀]).IsChain (fun x y => adj E x y = true) := by
          rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
          refine ⟨by simp, fun hxy => hVtour _ (by simpa using hxy)⟩
        have hchain : (a :: rest ++ [a]).IsChain (Graph (n, E)).Adj := by
          apply List.isChain_of_isChain_map (S := fun x y => adj E x y = true) Fin.val
            (fun x y => (adj_iff x y).mp)
          have ha_val : a.val = v₀ := by
            have := congrArg List.head? hLmap
            rw [hL] at this
            simpa using this
          simpa [List.map_append, ← hL, hLmap, ha_val] using hchain_nat
        have hperm_rot : (rest ++ [a]).Perm (a :: rest) := List.perm_append_singleton a rest
        rw [hL] at hLlen
        refine IsHamiltonian.of_cyclic_list (Graph (n, E)) (a :: rest ++ [a]) (by simp)
          (by rw [List.getLast_append_singleton]; rfl) hchain
          (hperm_rot.nodup_iff.mpr (hL ▸ hLnd)) ?_ (by simp at hLlen ⊢; omega)
        intro w
        have hw : w.val ∈ (a :: rest).map Fin.val := by rw [← hL, hLmap]; exact hallV w
        obtain ⟨u, hu, heq⟩ := List.mem_map.mp hw
        exact hperm_rot.mem_iff.mpr (Fin.ext heq ▸ hu)
  exact ⟨⟨⟨hwf_base, ⟨C, hKclique, hIindep⟩⟩, hsc⟩, ⟨by omega, hham⟩⟩

private theorem vertices_le_two_edges {n : ℕ} {E : Edges} (hn : 3 ≤ n)
    (hham : (Graph (n, E)).IsHamiltonian) : n ≤ 2 * E.length := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let ends := E.flatMap fun e => [e.1, e.2]
  have hsub : List.range n ⊆ ends := by
    intro a ha
    obtain ⟨u, hu⟩ := hham.connected.preconnected.exists_adj_of_nontrivial ⟨a, List.mem_range.mp ha⟩
    change _ ∧ ((a, u.val) ∈ E ∨ (u.val, a) ∈ E) at hu
    rcases hu.2 with h | h
    · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
    · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
  simpa [ends, List.length_flatMap, Nat.mul_comm] using
    (List.nodup_range.subperm hsub).length_le

private theorem check_complete {i : HamiltonianCycleUndirectedInstance} (hw : WellFormed i)
    (hf : HamiltonianCycleUndirectedFeasible i) : ∃ c : Certificate, check i c = true ∧
      (bitEncode c).length ≤ 32 * ((bitEncode i).length + 1) ^ 2 := by
  classical
  obtain ⟨n, E⟩ := i
  obtain ⟨⟨hwf_base, ⟨C, hK, hI⟩⟩, hsc⟩ := hw
  obtain ⟨hn, hham⟩ := hf
  change 3 ≤ n at hn
  obtain ⟨p, q, eI, eK, hgamma⟩ := exists_gammaFree_of_isStronglyChordal C hsc
  have hcard : p + q = n := by
    have hp : p = Cᶜ.card := by
      have h1 : p = Fintype.card {v : Fin n // v ∉ C} := by
        rw [← Fintype.card_fin p, Fintype.card_congr eI]
      rw [h1, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => Finset.mem_compl.symm)
    have hq : q = C.card := by
      rw [← Fintype.card_fin q, Fintype.card_congr eK, Fintype.card_coe]
    rw [hp, hq, Finset.card_compl_add_card, Fintype.card_fin]
  obtain ⟨v₀, w, hw_cyc⟩ := hham (by rw [Fintype.card_fin]; omega)
  let Vfin := w.dropLast.support
  let V := Vfin.map Fin.val
  have hVfin_len : Vfin.length = n :=
    hw_cyc.isHamiltonian_dropLast.length_support.trans (Fintype.card_fin n)
  have hVlen : V.length = n := by simp [V, hVfin_len]
  have hVnd : V.Nodup := hw_cyc.isHamiltonian_dropLast.isPath.support_nodup.map Fin.val_injective
  have hVlt : ∀ a ∈ V, a < n := by
    intro a ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact v.isLt
  let K : Ranked := (List.finRange q).map fun j => ((eK j).val.val, j.val)
  let I : Ranked := (List.finRange p).map fun j => ((eI j).val.val, j.val)
  have hK_mem : ∀ a r, (a, r) ∈ K ↔ ∃ j : Fin q, (eK j).val.val = a ∧ j.val = r := by
    intro a r
    simp [K]
  have hI_mem : ∀ a r, (a, r) ∈ I ↔ ∃ j : Fin p, (eI j).val.val = a ∧ j.val = r := by
    intro a r
    simp [I]
  refine ⟨(V, K, I), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, hwf_base.2.1⟩, ?_⟩, hVlen⟩, hVnd⟩, hVlt⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
      ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨h1, h2, h3, h4⟩ := hwf_base.2.2 e he
      simp only [edgeOk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · have hwc : (Vfin ++ [v₀]).IsChain (Graph (n, E)).Adj := by
        rw [Walk.support_dropLast_concat hw_cyc.not_nil]
        exact w.isChain_adj_support
      have hv₀ : Vfin.head? = some v₀ := by
        rw [List.head?_eq_some_head w.dropLast.support_ne_nil, Walk.head_support]
      have hVhead : V.headD 0 = v₀.val := by
        cases hVf : Vfin with
        | nil => simp [hVf] at hv₀
        | cons b bs =>
          simp only [hVf, List.head?_cons, Option.some.injEq] at hv₀
          simp [V, hVf, hv₀]
      have hchain_nat : (V ++ [V.headD 0]).IsChain (fun a b => adj E a b = true) := by
        rw [hVhead]
        have := List.isChain_map_of_isChain (S := fun a b => adj E a b = true) Fin.val
          (fun a b => (adj_iff a b).mpr) hwc
        simpa [V, List.map_append] using this
      cases hV : V with
      | nil => simp [hV] at hVlen; omega
      | cons a as =>
        rw [hV] at hchain_nat
        rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip] at hchain_nat
        intro pr hpr
        exact hchain_nat.2 (by simpa using hpr)
    · rintro ⟨a, r⟩ hmem
      obtain ⟨j, rfl, -⟩ := (hK_mem a r).mp hmem
      exact (eK j).val.isLt
    · rintro ⟨a, r⟩ hmem
      obtain ⟨j, rfl, -⟩ := (hI_mem a r).mp hmem
      exact (eI j).val.isLt
    · intro v hv
      have hvn : v < n := hVlt v hv
      simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
      by_cases hvC : (⟨v, hvn⟩ : Fin n) ∈ C
      · left
        let j := eK.symm ⟨⟨v, hvn⟩, hvC⟩
        exact ⟨((eK j).val.val, j.val), (hK_mem _ _).mpr ⟨j, rfl, rfl⟩, by simp [j]⟩
      · right
        let j := eI.symm ⟨⟨v, hvn⟩, hvC⟩
        exact ⟨((eI j).val.val, j.val), (hI_mem _ _).mpr ⟨j, rfl, rfl⟩, by simp [j]⟩
    · rintro ⟨a, r⟩ hK1 ⟨b, s⟩ hI1
      obtain ⟨j, rfl, rfl⟩ := (hK_mem a r).mp hK1
      obtain ⟨l, rfl, rfl⟩ := (hI_mem b s).mp hI1
      intro heq
      exact (eI l).property (Fin.ext heq ▸ (eK j).property)
    · rintro ⟨a, r⟩ hK1 ⟨b, s⟩ hK2
      obtain ⟨j, rfl, rfl⟩ := (hK_mem a r).mp hK1
      obtain ⟨l, rfl, rfl⟩ := (hK_mem b s).mp hK2
      simp only [cliquePairOk, Bool.and_eq_true, beq_iff_eq, decide_eq_decide, Bool.or_eq_true,
        decide_eq_true_eq]
      refine ⟨⟨fun h => congrArg Fin.val (eK.injective (Subtype.ext (Fin.ext h))),
        fun h => by rw [Fin.ext h]⟩, ?_⟩
      by_cases hjl : j = l
      · exact Or.inl (by rw [hjl])
      · exact Or.inr ((adj_iff _ _).mpr (hK (eK j).property (eK l).property
          (fun h => hjl (eK.injective (Subtype.ext h)))))
    · rintro ⟨a, r⟩ hI1 ⟨b, s⟩ hI2
      obtain ⟨j, rfl, rfl⟩ := (hI_mem a r).mp hI1
      obtain ⟨l, rfl, rfl⟩ := (hI_mem b s).mp hI2
      simp only [indepPairOk, Bool.and_eq_true, beq_iff_eq, decide_eq_decide, Bool.not_eq_true',
        ← Bool.not_eq_true, adj_iff]
      refine ⟨⟨fun h => congrArg Fin.val (eI.injective (Subtype.ext (Fin.ext h))),
        fun h => by rw [Fin.ext h]⟩, fun hadj => ?_⟩
      exact hI (Finset.mem_compl.mpr (eI j).property) (Finset.mem_compl.mpr (eI l).property)
        hadj.ne hadj
    · rintro ⟨a1, ra1⟩ h1 ⟨a2, ra2⟩ h2 ⟨b1, rb1⟩ h3 ⟨b2, rb2⟩ h4
      obtain ⟨i1, rfl, rfl⟩ := (hI_mem a1 ra1).mp h1
      obtain ⟨i2, rfl, rfl⟩ := (hI_mem a2 ra2).mp h2
      obtain ⟨j1, rfl, rfl⟩ := (hK_mem b1 rb1).mp h3
      obtain ⟨j2, rfl, rfl⟩ := (hK_mem b2 rb2).mp h4
      simp only [gammaOk, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        Bool.not_eq_false', not_lt]
      by_cases hi : i1.val < i2.val
      · by_cases hj : j1.val < j2.val
        · by_cases h11 : adj E (eI i1).val.val (eK j1).val.val = true
          · by_cases h12 : adj E (eI i1).val.val (eK j2).val.val = true
            · by_cases h21 : adj E (eI i2).val.val (eK j1).val.val = true
              · exact Or.inr ((adj_iff _ _).mpr (hgamma i1 i2 hi j1 j2 hj
                  ((adj_iff _ _).mp h11) ((adj_iff _ _).mp h12) ((adj_iff _ _).mp h21)))
              · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr h21))
            · exact Or.inl (Or.inl (Or.inr (Bool.eq_false_iff.mpr h12)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Bool.eq_false_iff.mpr h11))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Nat.le_of_not_lt hj)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Nat.le_of_not_lt hi)))))
  · -- Polynomial certificate length bound
    let B := (bitEncode (n, E)).length
    have hn_le : n ≤ 2 * B := (vertices_le_two_edges hn hham).trans (Nat.mul_le_mul_left 2
      ((PolyRaw.length_le_encode_list E).trans (PolyRaw.length_encode_snd_le (n, E))))
    have hnat : ∀ a < n, (bitEncode a).length ≤ B := fun a ha =>
      (PolyRaw.length_encode_nat_mono ha.le).trans (PolyRaw.length_encode_fst_le (n, E))
    have hranked : ∀ m ≤ n, ∀ f : Fin m → Fin n,
        (bitEncode ((List.finRange m).map fun j => ((f j).val, j.val))).length ≤
          m * (6 * B + 3) := by
      intro m hm f
      refine (PolyRaw.length_encode_list_le _ (3 * B + 1) fun pr hpr => ?_).trans_eq
        (by rw [List.length_map, List.length_finRange]; ring)
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hpr
      have h1 := hnat _ (f j).isLt
      have h2 := hnat _ (j.isLt.trans_le hm)
      rw [PolyRaw.length_encode_prod]
      dsimp only
      omega
    have hV_enc := PolyRaw.length_encode_list_le V B fun a ha => hnat a (hVlt a ha)
    have hK_enc : (bitEncode K).length ≤ _ := hranked q (by omega) fun j => (eK j).val
    have hI_enc : (bitEncode I).length ≤ _ := hranked p (by omega) fun j => (eI j).val
    rw [hVlen] at hV_enc
    rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
    change _ ≤ 32 * (B + 1) ^ 2
    nlinarith

/-! ### Membership in NP -/

/-- **HAMILTONIAN CIRCUIT on strongly chordal split graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitStronglyChordalSplit_mem_NP :
    hamiltonianCircuitStronglyChordalSplitDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cr := polyCanonical_list (polyCanonical_prod cn cn)
  have dr := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn cr) (polyDecodable_prod dn dr)
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod cr cr))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod dr dr))
    (P := fun i => WellFormed i ∧ HamiltonianCycleUndirectedFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound) (32 * (Polynomial.X + 1) ^ 2) fun i h => ?_
  · cases h : bitDecode (α := HamiltonianCycleUndirectedInstance) x <;>
      simp [hamiltonianCircuitStronglyChordalSplitDec, h]
  · simpa using check_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitStronglyChordalSplit
