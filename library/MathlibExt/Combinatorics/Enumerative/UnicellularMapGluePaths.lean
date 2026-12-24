/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Fintype.Pi
public import MathlibExt.Combinatorics.Enumerative.TopologicalChordDiagrams
import Mathlib.Tactic.IntervalCases

/-!
# Glue-path coefficients of unicellular maps

A *unicellular map* is a fatgraph with a single boundary component (Huang and Reidys 2014,
Section 2.2, Definition 2). Huang and Reidys (2014, Theorem 2) write the generating function
`C_g(z)` of unicellular maps of genus `g` by number of edges as
`∑_{t=0}^{g-1} κ_t^{(g)} z^{2g+t} / (1 - 4z)^{2g+t+1/2}` with `κ_t^{(g)} = a_t^{(g)} Cat(2g + t)`,
where the rational numbers `a_t^{(g)}` (their equation (3.6)) are a finite sum over *glue paths*:
genus sequences `0 = g₀ < g₁ < ⋯ < g_r = g` together with label sequences `t₁, …, t_r`. Their
Table 2 lists `κ_t^{(g)}` for `g ≤ 5`. Their equation (3.4) is a recursion for the generating
functions `C_g^{(k)}` of unicellular maps of genus `g` with `k` labelled vertices, and their
Lemma 2 (equation (3.2)) gives `C_0^{(k)}`.

Here:

* `UnicellularMap.gluePathCoeff g t` is the glue-path sum `a_t^{(g)}`, over the label sequences
  with `t₁ = 1`, `t_r = r - t` and steps `0` or `1`, as on the ATLAS roadmap page *Generating
  function of unicellular maps of genus g* (the source writes the condition as
  `0 = t₀ = t₁ ≤ t₂ ≤ ⋯ ≤ t_r = r - t` in its equation (3.6));
* `UnicellularMap.gluePathFormula g` is the series
  `∑_{t=0}^{g-1} a_t^{(g)} Cat(2g + t) z^{2g+t} / (1 - 4z)^{2g+t+1/2}`, where
  `Cat(n) = binom(2n, n) / (n + 1)` is Mathlib's `catalan n` (the Catalan numbers as the source
  defines them at the start of its Section 3, p. 11), with `(1 - 4z)^{-(n+1/2)}` read as the
  `(2n + 1)`-st power of `MetaMathlibExt.HarerZagier.centralBinomSeries`, as in
  `MetaMathlibExt.HarerZagier.chordFormula`.

## Main results

* `UnicellularMap.gluePathCoeff_mul_catalan_values`: for `g ≤ 3` and `t < g`, the products
  `a_t^{(g)} Cat(2g + t)` are the entries of the source's Table 2.
* `UnicellularMap.kappa_eq_gluePathCoeff_mul_catalan` and
  `UnicellularMap.gluePathFormula_eq_chordFormula`: for `g ≤ 3` and `t < g`,
  `a_t^{(g)} Cat(2g + t)` is the coefficient `κ_g(2g + t)` of `MetaMathlibExt.HarerZagier.kappa`,
  and for `g ≤ 3` the glue-path series is the series `MetaMathlibExt.HarerZagier.chordFormula g`.
* `UnicellularMap.gluePathFormula_one`: the glue-path series of genus `1` is `z² (1 - 4z)^{-5/2}`.
* `UnicellularMap.chordCount_one_two_and_three`: `chordCount 1 2 = 1` and `chordCount 1 3 = 10`;
  under the encoding described below, these are the numbers of rooted unicellular maps of genus `1`
  with `2` and `3` edges.
* `UnicellularMap.eq_gluePathFormula_of_trisection`: power series `C_g^{(k)}` that satisfy the
  source's recursion (3.4) and its genus-zero formula (3.2), the latter with `Cat` as defined at
  the start of its Section 3 (p. 11), have `C_g^{(0)} = gluePathFormula g` for every `g ≥ 1`.

The identity `chordSeries g = gluePathFormula g` for `g ≥ 1` is stated in
`WantedExt.Combinatorics.Enumerative.UnicellularMapGluePathsWanted`. There
`MetaMathlibExt.HarerZagier.chordSeries g`, the generating function of linear chord diagrams of
genus `g` by number of chords, counts the rooted unicellular maps of genus `g` by number of edges,
a rooted map with `n` edges being encoded by the pairing of its `2n` half-edges, labelled in the
order of its face from the root (the ATLAS roadmap page *Generating function of unicellular maps of
genus g*, its setting, after Huang and Reidys 2014, Section 2.2, Definition 2, equation (2.3) and
the Poincaré dual, p. 6).

## Implementation notes

In `gluePathCoeff`, a genus sequence is a map `G : Fin (r + 1) → ℕ` with values at most `g` and a
label sequence is a map `s : Fin r → ℕ` with values at most `r`, with `s i` the label `t_{i+1}`.
Every strictly increasing sequence from `0` to `g` has values at most `g`, and every sequence that
starts at `1` and grows by at most `1` at each step has values at most `r`. The upper index
`2g + t - (2g_{i-1} + (i - 1)) + t_i` of the source's equation (3.6) is written
`2g + t + t_i - (2g_{i-1} + (i - 1))` in natural numbers. The bodies of the two definitions are not
exported; `gluePathCoeff_def` and `gluePathFormula_def` unfold them.

## References

* [F. W. D. Huang and C. M. Reidys, *Shapes of topological RNA structures* (Sections 2.2 and 3,
  Lemma 2, Theorem 2, equations (3.2) and (3.4)–(3.6), Table 2)][huang2014shapes]
* The ATLAS roadmap page *Generating function of unicellular maps of genus g*.
-/

public section

namespace MetaMathlibExt.UnicellularMap

open Finset MetaMathlibExt.HarerZagier

/-- **Glue-path coefficients of unicellular maps.** For natural numbers $g$ and $t$, the
rational number

$$a^{(g)}_t = \sum_{r=1}^{g} \sum_{(g_i)} \sum_{(t_i)} \prod_{i=1}^{r} \frac{1}{2 g_i}
\binom{2g + t + t_i - (2 g_{i-1} + (i - 1))}{2 (g_i - g_{i-1}) + 1},$$

where, for each $r$, the middle sum runs over the integer sequences
$0 = g_0 < g_1 < \dots < g_r = g$ and the inner sum over the integer sequences
$t_1, \dots, t_r$ with $t_1 = 1$, $t_r = r - t$ and $t_{i+1} - t_i \in \{0, 1\}$ for
$1 \le i < r$. The differences $2g + t + t_i - (2 g_{i-1} + (i - 1))$ and $r - t$ are taken in
the natural numbers (truncated subtraction). For $g = 0$ the sum is empty and $a^{(0)}_t = 0$.

Source: the ATLAS roadmap page *Generating function of unicellular maps of genus g*, after the
coefficients $a^{(g)}_t$ of [F. W. D. Huang and C. M. Reidys, *Shapes of topological RNA
structures* (Section 3, Theorem 2, equation (3.6))][huang2014shapes], which are written there with
the inner sum over the integer sequences with $0 = t_0 = t_1 \le t_2 \le \dots \le t_r = r - t$. -/
def gluePathCoeff (g t : ℕ) : ℚ :=
  ∑ r ∈ Icc 1 g,
    ∑ G ∈ (Fintype.piFinset fun _ : Fin (r + 1) => range (g + 1)) with
        G 0 = 0 ∧ G (Fin.last r) = g ∧ ∀ i : Fin r, G i.castSucc < G i.succ,
      ∑ s ∈ (Fintype.piFinset fun _ : Fin r => range (r + 1)) with
          (∀ i : Fin r, (i : ℕ) = 0 → s i = 1) ∧ (∀ i : Fin r, (i : ℕ) + 1 = r → s i = r - t) ∧
            ∀ i j : Fin r, (j : ℕ) = i + 1 → s j = s i ∨ s j = s i + 1,
        ∏ i : Fin r, (((2 * g + t + s i - (2 * G i.castSucc + i)).choose
          (2 * (G i.succ - G i.castSucc) + 1) : ℚ) / (2 * G i.succ))

-- Unfolds `gluePathCoeff`, whose body the module does not export.
theorem gluePathCoeff_def (g t : ℕ) :
    gluePathCoeff g t =
      ∑ r ∈ Icc 1 g,
        ∑ G ∈ (Fintype.piFinset fun _ : Fin (r + 1) => range (g + 1)) with
            G 0 = 0 ∧ G (Fin.last r) = g ∧ ∀ i : Fin r, G i.castSucc < G i.succ,
          ∑ s ∈ (Fintype.piFinset fun _ : Fin r => range (r + 1)) with
              (∀ i : Fin r, (i : ℕ) = 0 → s i = 1) ∧
                (∀ i : Fin r, (i : ℕ) + 1 = r → s i = r - t) ∧
                ∀ i j : Fin r, (j : ℕ) = i + 1 → s j = s i ∨ s j = s i + 1,
            ∏ i : Fin r, (((2 * g + t + s i - (2 * G i.castSucc + i)).choose
              (2 * (G i.succ - G i.castSucc) + 1) : ℚ) / (2 * G i.succ)) := by
  rw [gluePathCoeff]

/-- **Glue-path series of unicellular maps of genus $g$.** For a natural number $g$, the power
series

$$\sum_{t=0}^{g-1} a^{(g)}_t \, \mathrm{Cat}(2g + t) \, \frac{z^{2g+t}}{(1 - 4z)^{2g+t+1/2}}$$

in $\mathbb{Q}[[z]]$, where $a^{(g)}_t$ is the glue-path coefficient, $\mathrm{Cat}(n) =
\frac{1}{n+1}\binom{2n}{n}$ is the $n$-th Catalan number, and $(1 - 4z)^{-(n + 1/2)}$ is read as
the $(2n + 1)$-st power of the central binomial series $\sum_{k \ge 0} \binom{2k}{k} z^k$. For
$g = 0$ the sum is empty and the series is $0$.

Source: the ATLAS roadmap page *Generating function of unicellular maps of genus g*, after the
right-hand side of equation (3.5) of [F. W. D. Huang and C. M. Reidys, *Shapes of topological RNA
structures* (Section 3, Theorem 2)][huang2014shapes], whose coefficients are written there with
the inner sum of equation (3.6) over the integer sequences with
$0 = t_0 = t_1 \le t_2 \le \dots \le t_r = r - t$; the Catalan numbers here are those the source
defines at the start of its Section 3 (p. 11). -/
noncomputable def gluePathFormula (g : ℕ) : PowerSeries ℚ :=
  ∑ t ∈ range g, PowerSeries.C (gluePathCoeff g t * catalan (2 * g + t)) *
    PowerSeries.X ^ (2 * g + t) * centralBinomSeries ^ (2 * (2 * g + t) + 1)

-- Unfolds `gluePathFormula`, whose body the module does not export.
theorem gluePathFormula_def (g : ℕ) :
    gluePathFormula g =
      ∑ t ∈ range g, PowerSeries.C (gluePathCoeff g t * catalan (2 * g + t)) *
        PowerSeries.X ^ (2 * g + t) * centralBinomSeries ^ (2 * (2 * g + t) + 1) := by
  rw [gluePathFormula]

/-- **The coefficients $\kappa^{(g)}_t$ for genus at most three.** With
$\kappa^{(g)}_t = a^{(g)}_t \, \mathrm{Cat}(2g + t)$, where $a^{(g)}_t$ is the glue-path
coefficient and $\mathrm{Cat}(n) = \frac{1}{n+1}\binom{2n}{n}$ the $n$-th Catalan number:
$\kappa^{(1)}_0 = 1$; $\kappa^{(2)}_0 = 21$ and $\kappa^{(2)}_1 = 105$; $\kappa^{(3)}_0 = 1485$,
$\kappa^{(3)}_1 = 18018$ and $\kappa^{(3)}_2 = 50050$.

Source: derived here; these are the entries for $g \le 3$ of the table of $\kappa^{(g)}_t$ in
[F. W. D. Huang and C. M. Reidys, *Shapes of topological RNA structures* (Section 3,
Table 2)][huang2014shapes], which lists them for $g \le 5$. -/
theorem gluePathCoeff_mul_catalan_values :
    gluePathCoeff 1 0 * catalan 2 = 1 ∧
      gluePathCoeff 2 0 * catalan 4 = 21 ∧ gluePathCoeff 2 1 * catalan 5 = 105 ∧
      gluePathCoeff 3 0 * catalan 6 = 1485 ∧ gluePathCoeff 3 1 * catalan 7 = 18018 ∧
      gluePathCoeff 3 2 * catalan 8 = 50050 := by
  decide +kernel

/-- **Glue-path coefficients and the coefficients $\kappa_g(n)$ agree for genus at most three.** For
$1 \le g \le 3$ and $0 \le t \le g - 1$,
$\kappa_g(2g + t) = a^{(g)}_t \, \mathrm{Cat}(2g + t)$, where $a^{(g)}_t$ is the glue-path
coefficient, $\mathrm{Cat}(n) = \frac{1}{n+1}\binom{2n}{n}$ is the $n$-th Catalan number, and the
rational numbers $\kappa_g(n)$ (`MetaMathlibExt.HarerZagier.kappa`) are given by $\kappa_0(n) = 0$,
$\kappa_1(n) = 1$ for $n = 2$ and $0$ otherwise, and, for $g \ge 2$,
$(n + 1) \kappa_g(n) = (n - 1)(2n - 1)(2n - 3) \kappa_{g-1}(n - 2) +
2 (2n - 1)(2n - 3)(2n - 5) \kappa_{g-1}(n - 3)$, a term whose index $n - 2$ or $n - 3$ is negative
being $0$.

Source: derived here. -/
theorem kappa_eq_gluePathCoeff_mul_catalan {g t : ℕ} (hg : g ≤ 3) (ht : t < g) :
    kappa g (2 * g + t) = gluePathCoeff g t * catalan (2 * g + t) := by
  interval_cases g <;> interval_cases t <;> decide +kernel

/-- **Glue-path series and the series of the $\kappa_g(n)$ agree for genus at most three.** For
$g \le 3$,

$$\sum_{t=0}^{g-1} a^{(g)}_t \, \mathrm{Cat}(2g + t) \, \frac{z^{2g+t}}{(1 - 4z)^{2g+t+1/2}} =
\sum_{n=2g}^{3g-1} \kappa_g(n) \, \frac{z^n}{(1 - 4z)^{n+1/2}}$$

in $\mathbb{Q}[[z]]$, where $a^{(g)}_t$ is the glue-path coefficient,
$\mathrm{Cat}(n) = \frac{1}{n+1}\binom{2n}{n}$ is the $n$-th Catalan number, the rational numbers
$\kappa_g(n)$ (`MetaMathlibExt.HarerZagier.kappa`) are given by $\kappa_0(n) = 0$,
$\kappa_1(n) = 1$ for $n = 2$ and $0$ otherwise, and, for $g \ge 2$,
$(n + 1) \kappa_g(n) = (n - 1)(2n - 1)(2n - 3) \kappa_{g-1}(n - 2) +
2 (2n - 1)(2n - 3)(2n - 5) \kappa_{g-1}(n - 3)$, a term whose index $n - 2$ or $n - 3$ is negative
being $0$, and $(1 - 4z)^{-(n + 1/2)}$ is read as the $(2n + 1)$-st power of the central binomial
series $\sum_{k \ge 0} \binom{2k}{k} z^k$. For $g = 0$ both sums are empty.

Source: derived here. -/
theorem gluePathFormula_eq_chordFormula {g : ℕ} (hg : g ≤ 3) :
    gluePathFormula g = chordFormula g := by
  rw [gluePathFormula, chordFormula, Finset.sum_Ico_eq_sum_range,
    show 3 * g - 2 * g = g by omega]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [kappa_eq_gluePathCoeff_mul_catalan hg (Finset.mem_range.mp ht)]

/-- **Glue-path series of genus one.** The glue-path series of genus $1$ is
$z^2 (1 - 4z)^{-5/2}$, that is $\kappa^{(1)}_0 = a^{(1)}_0 \, \mathrm{Cat}(2) = 1$ times
$z^2$ times the fifth power of the central binomial series $\sum_{k \ge 0} \binom{2k}{k} z^k$.

Source: derived here. -/
theorem gluePathFormula_one :
    gluePathFormula 1 = PowerSeries.X ^ 2 * centralBinomSeries ^ 5 := by
  have h : gluePathCoeff 1 0 * catalan 2 = 1 := gluePathCoeff_mul_catalan_values.1
  simp only [gluePathFormula, Finset.sum_range_one, Nat.reduceMul, Nat.reduceAdd, h, map_one,
    one_mul]

/-- **Rooted unicellular maps of genus one with two and three edges.** For $n = 2$ there is $1$,
and for $n = 3$ there are $10$, fixed-point-free involutions $\sigma$ of $\{0, \dots, 2n - 1\}$
with $(n + 1 - b)/2 = 1$, where $b$ is the number of cycles of $\gamma \circ \sigma$ and $\gamma$
sends $i$ to $i + 1$ for $i < 2n - 1$ and $2n - 1$ to $0$. Labelling the $2n$ half-edges of a
rooted unicellular map with $n$ edges $0, \dots, 2n - 1$ in the order of its face, starting at the
root, these involutions are the pairings of the half-edges into edges of the rooted unicellular
maps of genus $1$ with $n$ edges, $b$ being the number of vertices.

Source: the ATLAS roadmap page *Generating function of unicellular maps of genus g* (its setting
and the example after its theorem). -/
theorem chordCount_one_two_and_three : chordCount 1 2 = 1 ∧ chordCount 1 3 = 10 := by
  decide +kernel

/-! ### Glue-path sums sorted by their last gluing -/

-- The proof of `eq_gluePathFormula_of_trisection` sorts the glue paths by their last gluing. For
-- each `g` and `k`, `topSum C g k` is the sum of the series `C 0 (2g + t + k + 1)`, `t < g`,
-- weighted by the glue-path sums with the upper indices shifted by `k` (`pathSum g t k`); by
-- induction on `g`, the recursion (3.4) gives `C (g + 1) k = topSum C (g + 1) k + topSum C (g + 1)
-- (k - 1)` (the second term for `k ≥ 1` only), and for `k = 0` the genus-zero formula (3.2) turns
-- `topSum C g 0` into the glue-path series.

-- genus sequences `0 = G 0 < G 1 < ⋯ < G r = g`
private def genusSeqs (g r : ℕ) : Finset (Fin (r + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (r + 1) => range (g + 1)).filter fun G =>
    G 0 = 0 ∧ G (Fin.last r) = g ∧ ∀ i : Fin r, G i.castSucc < G i.succ

-- label sequences `s 0 = 1`, `s (r - 1) = r - t`, steps `0` or `1`
private def labelSeqs (r t : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => range (r + 1)).filter fun s =>
    (∀ i : Fin r, (i : ℕ) = 0 → s i = 1) ∧ (∀ i : Fin r, (i : ℕ) + 1 = r → s i = r - t) ∧
      ∀ i j : Fin r, (j : ℕ) = i + 1 → s j = s i ∨ s j = s i + 1

private theorem mem_genusSeqs {g r : ℕ} {G : Fin (r + 1) → ℕ} :
    G ∈ genusSeqs g r ↔ (∀ i, G i < g + 1) ∧ G 0 = 0 ∧ G (Fin.last r) = g ∧
      ∀ i : Fin r, G i.castSucc < G i.succ := by
  simp [genusSeqs]

private theorem strictMono_of_mem_genusSeqs {g r : ℕ} {G : Fin (r + 1) → ℕ}
    (hG : G ∈ genusSeqs g r) : StrictMono G :=
  Fin.strictMono_iff_lt_succ.2 (mem_genusSeqs.1 hG).2.2.2

private theorem sum_genusSeqs_succ (g r : ℕ) (φ : (Fin (r + 2) → ℕ) → ℚ) :
    ∑ G ∈ genusSeqs g (r + 1), φ G = ∑ h ∈ range g, ∑ G ∈ genusSeqs h r, φ (Fin.snoc G g) := by
  rw [Finset.sum_sigma']
  refine (Finset.sum_nbij' (fun x => Fin.snoc x.2 g)
    (fun G => ⟨G (Fin.last r).castSucc, Fin.init G⟩) ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨h, G⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    obtain ⟨hh, hG⟩ := hx
    obtain ⟨hb, h0, hl, hs⟩ := mem_genusSeqs.1 hG
    refine mem_genusSeqs.2 ⟨fun i => ?_, ?_, ?_, fun i => ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc]; have := hb j; omega
      · simp
    · have h0' : (0 : Fin (r + 2)) = Fin.castSucc (0 : Fin (r + 1)) := rfl
      rw [h0', Fin.snoc_castSucc]
      exact h0
    · simp
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hs j
      · simpa [hl] using hh
  · intro G hG
    obtain ⟨hb, h0, hl, hs⟩ := mem_genusSeqs.1 hG
    have hmono := strictMono_of_mem_genusSeqs hG
    simp only [Finset.mem_sigma, Finset.mem_range]
    refine ⟨?_, mem_genusSeqs.2 ⟨fun i => ?_, ?_, rfl, fun i => ?_⟩⟩
    · have := hs (Fin.last r); rwa [Fin.succ_last, hl] at this
    · exact Nat.lt_succ_of_le (hmono.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)))
    · exact h0
    · change G i.castSucc.castSucc < G i.succ.castSucc
      rw [← Fin.succ_castSucc]
      exact hs i.castSucc
  · rintro ⟨h, G⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    simp [(mem_genusSeqs.1 hx.2).2.2.1]
  · intro G hG
    simp only
    rw [← (mem_genusSeqs.1 hG).2.2.1, Fin.snoc_init_self]
  · intro x _
    rfl

private theorem mem_labelSeqs {r t : ℕ} {s : Fin r → ℕ} :
    s ∈ labelSeqs r t ↔ (∀ i, s i < r + 1) ∧ (∀ i : Fin r, (i : ℕ) = 0 → s i = 1) ∧
      (∀ i : Fin r, (i : ℕ) + 1 = r → s i = r - t) ∧
      ∀ i j : Fin r, (j : ℕ) = i + 1 → s j = s i ∨ s j = s i + 1 := by
  simp [labelSeqs]

private theorem bounds_of_mem_labelSeqs {r t : ℕ} {s : Fin r → ℕ} (hs : s ∈ labelSeqs r t)
    (i : Fin r) :
    1 ≤ s i ∧ s i ≤ (i : ℕ) + 1 := by
  obtain ⟨-, h0, -, hstep⟩ := mem_labelSeqs.1 hs
  suffices H : ∀ n (hn : n < r), 1 ≤ s ⟨n, hn⟩ ∧ s ⟨n, hn⟩ ≤ n + 1 from H i i.2
  intro n
  induction n with
  | zero => intro hn; have := h0 ⟨0, hn⟩ rfl; omega
  | succ n ih =>
    intro hn
    have hn' : n < r := by omega
    obtain ⟨h1, h2⟩ := ih hn'
    rcases hstep ⟨n, hn'⟩ ⟨n + 1, hn⟩ rfl with h | h <;> omega

private theorem snoc_mem_labelSeqs {r t a : ℕ} {s : Fin (r + 1) → ℕ} :
    (Fin.snoc s a : Fin (r + 2) → ℕ) ∈ labelSeqs (r + 2) t ↔
      (∀ i, s i ≤ r + 2) ∧ a ≤ r + 2 ∧ (∀ i : Fin (r + 1), (i : ℕ) = 0 → s i = 1) ∧
        a = r + 2 - t ∧ (∀ i j : Fin (r + 1), (j : ℕ) = i + 1 → s j = s i ∨ s j = s i + 1) ∧
        (a = s (Fin.last r) ∨ a = s (Fin.last r) + 1) := by
  rw [mem_labelSeqs]
  constructor
  · rintro ⟨hb, h0, hl, hstep⟩
    refine ⟨fun i => by simpa using hb i.castSucc, by simpa using hb (Fin.last _),
      fun i hi => by simpa using h0 i.castSucc (by simpa using hi),
      by simpa using hl (Fin.last _) (by simp),
      fun i j hij => by simpa using hstep i.castSucc j.castSucc (by simpa using hij), ?_⟩
    simpa using hstep (Fin.last r).castSucc (Fin.last (r + 1)) (by simp)
  · rintro ⟨hb, ha, h0, hl, hstep, hlast⟩
    refine ⟨fun i => ?_, fun i hi => ?_, fun i hi => ?_, fun i j hij => ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · simpa using hb i
      · simpa using ha
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · simpa using h0 i (by simpa using hi)
      · simp at hi
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · simp at hi; omega
      · simpa using hl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
        · simpa using hstep i j (by simpa using hij)
        · simp at hij; omega
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
        · have hi : i = Fin.last r := by ext; simp at hij; simp; omega
          subst hi
          simpa [eq_comm] using hlast
        · simp at hij

private theorem sum_labelSeqs_succ_succ (r t : ℕ) (ψ : (Fin (r + 2) → ℕ) → ℚ) :
    ∑ s ∈ labelSeqs (r + 2) t, ψ s =
      (if 1 ≤ t then ∑ s ∈ labelSeqs (r + 1) (t - 1), ψ (Fin.snoc s (r + 2 - t)) else 0) +
        ∑ s ∈ labelSeqs (r + 1) t, ψ (Fin.snoc s (r + 2 - t)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (labelSeqs (r + 2) t)
    (fun s => s (Fin.last (r + 1)) = s (Fin.last r).castSucc)]
  have key : ∀ s ∈ labelSeqs (r + 2) t, Fin.snoc (Fin.init s) (r + 2 - t) = s := by
    intro s hs
    have hl := (mem_labelSeqs.1 hs).2.2.1 (Fin.last (r + 1)) (by simp)
    rw [← hl, Fin.snoc_init_self]
  congr 1
  · split_ifs with ht
    · refine Finset.sum_nbij' Fin.init (fun s => Fin.snoc s (r + 2 - t)) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter] at hs
        obtain ⟨hs, hA⟩ := hs
        have hbd := bounds_of_mem_labelSeqs hs
        have hs2 := hs
        rw [← Fin.snoc_init_self s] at hs2
        obtain ⟨-, -, h0, hl, hstep, -⟩ := snoc_mem_labelSeqs.1 hs2
        refine mem_labelSeqs.2 ⟨fun i => ?_, h0, fun i hi => ?_, hstep⟩
        · have := (hbd i.castSucc).2; simp only [Fin.val_castSucc] at this
          change s i.castSucc < r + 1 + 1; omega
        · have hi' : i = Fin.last r := by ext; simp; omega
          subst hi'
          change s (Fin.last r).castSucc = r + 1 - (t - 1)
          rw [← hA, hl]; omega
      · intro s hs
        obtain ⟨hb, h0, hl, hstep⟩ := mem_labelSeqs.1 hs
        have hl' := hl (Fin.last r) (by simp)
        rw [Finset.mem_filter]
        refine ⟨snoc_mem_labelSeqs.2 ⟨fun i => by have := hb i; omega, by omega, h0, rfl, hstep,
          Or.inl (by rw [hl']; omega)⟩, ?_⟩
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        rw [hl']; omega
      · intro s hs
        exact key s (Finset.mem_filter.1 hs).1
      · intro s _
        exact Fin.init_snoc _ _
      · intro s hs
        rw [key s (Finset.mem_filter.1 hs).1]
    · refine Finset.sum_eq_zero fun s hs => ?_
      exfalso
      rw [Finset.mem_filter] at hs
      obtain ⟨hs, hA⟩ := hs
      have hl := (mem_labelSeqs.1 hs).2.2.1 (Fin.last (r + 1)) (by simp)
      have := (bounds_of_mem_labelSeqs hs (Fin.last r).castSucc).2
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
  · refine Finset.sum_nbij' Fin.init (fun s => Fin.snoc s (r + 2 - t)) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs
      obtain ⟨hs, hA⟩ := hs
      have hbd := bounds_of_mem_labelSeqs hs
      have hs2 := hs
      rw [← Fin.snoc_init_self s] at hs2
      obtain ⟨-, -, h0, hl, hstep, hlast⟩ := snoc_mem_labelSeqs.1 hs2
      refine mem_labelSeqs.2 ⟨fun i => ?_, h0, fun i hi => ?_, hstep⟩
      · have := (hbd i.castSucc).2; simp only [Fin.val_castSucc] at this
        change s i.castSucc < r + 1 + 1; omega
      · have hi' : i = Fin.last r := by ext; simp; omega
        subst hi'
        have h1 := (hbd (Fin.last (r + 1))).1
        rcases hlast with h | h
        · exact absurd h hA
        · change s (Fin.last r).castSucc = r + 1 - t
          have : Fin.init s (Fin.last r) = s (Fin.last r).castSucc := rfl
          omega
    · intro s hs
      obtain ⟨hb, h0, hl, hstep⟩ := mem_labelSeqs.1 hs
      have hl' := hl (Fin.last r) (by simp)
      have h1 := (bounds_of_mem_labelSeqs hs (Fin.last r)).1
      rw [Finset.mem_filter]
      refine ⟨snoc_mem_labelSeqs.2 ⟨fun i => by have := hb i; omega, by omega, h0, rfl, hstep,
        Or.inr (by rw [hl']; omega)⟩, ?_⟩
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [hl']; omega
    · intro s hs
      exact key s (Finset.mem_filter.1 hs).1
    · intro s _
      exact Fin.init_snoc _ _
    · intro s hs
      rw [key s (Finset.mem_filter.1 hs).1]

private theorem le_of_mem_genusSeqs {g r : ℕ} {G : Fin (r + 1) → ℕ} (hG : G ∈ genusSeqs g r)
    (i : Fin (r + 1)) :
    (i : ℕ) ≤ G i := by
  obtain ⟨-, h0, -, hs⟩ := mem_genusSeqs.1 hG
  suffices H : ∀ n (hn : n < r + 1), n ≤ G ⟨n, hn⟩ from H i i.2
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro hn
    have := ih (by omega)
    have h2 := hs ⟨n, by omega⟩
    simp only [Fin.castSucc_mk, Fin.succ_mk] at h2
    omega

private theorem genusSeqs_eq_empty {g r : ℕ} (h : g < r) : genusSeqs g r = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun G hG => ?_
  have := le_of_mem_genusSeqs hG (Fin.last r)
  rw [(mem_genusSeqs.1 hG).2.2.1, Fin.val_last] at this
  omega

private theorem labelSeqs_eq_empty {r t : ℕ} (hr : 1 ≤ r) (h : r ≤ t) : labelSeqs r t = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
  rcases r with _ | r
  · omega
  · have hl := (mem_labelSeqs.1 hs).2.2.1 (Fin.last r) (by simp)
    have := (bounds_of_mem_labelSeqs hs (Fin.last r)).1
    omega

private theorem genusSeqs_zero (h : ℕ) : genusSeqs h 0 = if h = 0 then {fun _ => 0} else ∅ := by
  ext G
  rw [mem_genusSeqs]
  split_ifs with hh
  · subst hh
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨-, h0, -, -⟩
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact h0
    · rintro rfl
      exact ⟨fun _ => by norm_num, rfl, rfl, fun i => i.elim0⟩
  · simp only [Finset.notMem_empty, iff_false]
    rintro ⟨-, h0, hl, -⟩
    exact hh (hl.symm.trans h0)

private theorem labelSeqs_one (t : ℕ) : labelSeqs 1 t = if t = 0 then {fun _ => 1} else ∅ := by
  ext s
  rw [mem_labelSeqs]
  split_ifs with ht
  · subst ht
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨-, h0, -, -⟩
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact h0 0 rfl
    · rintro rfl
      refine ⟨fun _ => by norm_num, fun _ _ => rfl, fun _ _ => rfl, fun i j hij => ?_⟩
      have := j.2; have := i.2; omega
  · simp only [Finset.notMem_empty, iff_false]
    rintro ⟨-, h0, hl, -⟩
    have h1 := h0 0 rfl
    have h2 := hl 0 rfl
    omega

-- one factor of the product, with the offset `k` added to the upper index
private def pathFactor (g t k r : ℕ) (G : Fin (r + 1) → ℕ) (s : Fin r → ℕ) (i : Fin r) : ℚ :=
  ((2 * g + t + k + s i - (2 * G i.castSucc + i)).choose (2 * (G i.succ - G i.castSucc) + 1) : ℚ) /
    (2 * G i.succ)

-- the sum over the glue paths of length `r`
private def pathSumOfLength (g t k r : ℕ) : ℚ :=
  ∑ G ∈ genusSeqs g r, ∑ s ∈ labelSeqs r t, ∏ i : Fin r, pathFactor g t k r G s i

-- the sum over all glue paths; `pathSum g t 0` is `gluePathCoeff g t`
private def pathSum (g t k : ℕ) : ℚ := ∑ r ∈ range g, pathSumOfLength g t k (r + 1)

private theorem gluePathCoeff_eq_pathSum (g t : ℕ) : gluePathCoeff g t = pathSum g t 0 := by
  rw [gluePathCoeff, pathSum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [add_comm 1 r]
  simp only [pathSumOfLength, pathFactor, genusSeqs, labelSeqs, add_zero]

private theorem pathFactor_snoc_castSucc {g t k h t' k' r a : ℕ} (G : Fin (r + 1) → ℕ)
    (s : Fin r → ℕ)
    (heq : 2 * g + t + k = 2 * h + t' + k') (i : Fin r) :
    pathFactor g t k (r + 1) (Fin.snoc G g) (Fin.snoc s a) i.castSucc =
      pathFactor h t' k' r G s i := by
  simp only [pathFactor, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.val_castSucc, heq]

private theorem pathFactor_snoc_last {g t k r a : ℕ} (G : Fin (r + 1) → ℕ) (s : Fin r → ℕ) :
    pathFactor g t k (r + 1) (Fin.snoc G g) (Fin.snoc s a) (Fin.last r) =
      ((2 * g + t + k + a - (2 * G (Fin.last r) + r)).choose
        (2 * (g - G (Fin.last r)) + 1) : ℚ) / (2 * g) := by
  simp [pathFactor]

private theorem pathSumOfLength_succ_succ (g t k r : ℕ) :
    pathSumOfLength g t k (r + 2) = ∑ h ∈ range g,
      ((k + 2 * (g - h) + 1).choose (2 * (g - h) + 1) : ℚ) / (2 * g) *
        ((if 1 ≤ t then pathSumOfLength h (t - 1) (k + 2 * (g - h) + 1) (r + 1) else 0) +
          pathSumOfLength h t (k + 2 * (g - h)) (r + 1)) := by
  rw [pathSumOfLength, sum_genusSeqs_succ]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hhg : h < g := Finset.mem_range.1 hh
  by_cases ht : t ≤ r + 2
  · have key : ∀ (t' k' : ℕ), 2 * g + t + k = 2 * h + t' + k' →
        ∀ G ∈ genusSeqs h (r + 1), ∀ s : Fin (r + 1) → ℕ,
          ∏ i : Fin (r + 2), pathFactor g t k (r + 2) (Fin.snoc G g) (Fin.snoc s (r + 2 - t)) i =
            (∏ i : Fin (r + 1), pathFactor h t' k' (r + 1) G s i) *
              (((k + 2 * (g - h) + 1).choose (2 * (g - h) + 1) : ℚ) / (2 * g)) := by
      intro t' k' heq G hG s
      rw [Fin.prod_univ_castSucc]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => pathFactor_snoc_castSucc G s heq i
      · rw [pathFactor_snoc_last, (mem_genusSeqs.1 hG).2.2.1,
          show 2 * g + t + k + (r + 2 - t) - (2 * h + (r + 1)) = k + 2 * (g - h) + 1 by omega]
    rw [Finset.sum_congr rfl fun G _ => sum_labelSeqs_succ_succ r t _]
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    · split_ifs with h1
      · rw [pathSumOfLength, Finset.mul_sum]
        refine Finset.sum_congr rfl fun G hG => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [key (t - 1) (k + 2 * (g - h) + 1) (by omega) G hG s, mul_comm]
      · simp
    · rw [pathSumOfLength, Finset.mul_sum]
      refine Finset.sum_congr rfl fun G hG => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [key t (k + 2 * (g - h)) (by omega) G hG s, mul_comm]
  · have e1 : labelSeqs (r + 1) t = ∅ := labelSeqs_eq_empty (by omega) (by omega)
    have e2 : labelSeqs (r + 1) (t - 1) = ∅ := labelSeqs_eq_empty (by omega) (by omega)
    have e3 : labelSeqs (r + 2) t = ∅ := labelSeqs_eq_empty (by omega) (by omega)
    simp [pathSumOfLength, e1, e2, e3]

private theorem pathSumOfLength_one (g t k : ℕ) :
    pathSumOfLength g t k 1 = ∑ h ∈ range g,
      ((k + 2 * (g - h) + 1).choose (2 * (g - h) + 1) : ℚ) / (2 * g) *
        (if h = 0 ∧ t = 0 then 1 else 0) := by
  rw [pathSumOfLength, sum_genusSeqs_succ]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [genusSeqs_zero, labelSeqs_one]
  by_cases h0 : h = 0
  · by_cases ht : t = 0
    · subst h0; subst ht
      have hs1 : (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin 1 => 0) g : Fin 2 → ℕ) 1 = g := rfl
      simp [pathFactor, hs1, show 2 * g + k + 1 = k + 2 * g + 1 by omega]
    · simp [h0, ht]
  · simp [h0]

private theorem pathSumOfLength_eq_zero {h t k r : ℕ} (hr : h < r) :
    pathSumOfLength h t k r = 0 := by
  simp [pathSumOfLength, genusSeqs_eq_empty hr]

private theorem pathSum_eq_sum_range {h t k n : ℕ} (hn : h ≤ n) :
    pathSum h t k = ∑ r ∈ range n, pathSumOfLength h t k (r + 1) := by
  rw [pathSum, ← Finset.sum_range_add_sum_Ico _ hn]
  rw [Finset.sum_eq_zero (s := Finset.Ico h n) fun r hr =>
      pathSumOfLength_eq_zero (by simp at hr; omega),
    add_zero]

private theorem pathSum_succ (g t k : ℕ) :
    pathSum (g + 1) t k = ∑ h ∈ range (g + 1),
      ((k + 2 * (g + 1 - h) + 1).choose (2 * (g + 1 - h) + 1) : ℚ) / (2 * (g + 1 : ℕ)) *
        ((if h = 0 ∧ t = 0 then 1 else 0) +
          (if 1 ≤ t then pathSum h (t - 1) (k + 2 * (g + 1 - h) + 1) else 0) +
            pathSum h t (k + 2 * (g + 1 - h))) := by
  rw [pathSum, Finset.sum_range_succ', pathSumOfLength_one]
  simp only [pathSumOfLength_succ_succ]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hhg : h ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, pathSum_eq_sum_range (t := t) hhg,
    pathSum_eq_sum_range (t := t - 1) hhg]
  split_ifs <;> simp [Finset.sum_const_zero] <;> ring

private theorem pathSum_eq_zero_of_le {h t k : ℕ} (ht : h ≤ t) : pathSum h t k = 0 := by
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [Finset.mem_range] at hr
  simp [pathSumOfLength, labelSeqs_eq_empty (r := r + 1) (t := t) (by omega) (by omega)]

private theorem sum_range_pathSum_smul {h n K : ℕ} (hn : h ≤ n) (f : ℕ → PowerSeries ℚ) :
    ∑ t ∈ range n, pathSum h t K • f t = ∑ t ∈ range h, pathSum h t K • f t := by
  rw [← Finset.sum_range_add_sum_Ico _ hn,
    Finset.sum_eq_zero (s := Finset.Ico h n) fun t ht => by
      rw [pathSum_eq_zero_of_le (by simp at ht; omega), zero_smul], add_zero]

-- the part of `C g k` from the glue paths whose last gluing creates an unlabelled vertex
private noncomputable def topSum (C : ℕ → ℕ → PowerSeries ℚ) (g k : ℕ) : PowerSeries ℚ :=
  ∑ t ∈ range g, pathSum g t k • C 0 (2 * g + t + k + 1)

private theorem topSum_zero (C : ℕ → ℕ → PowerSeries ℚ) (k : ℕ) : topSum C 0 k = 0 := by
  simp [topSum]

private theorem topSum_succ (C : ℕ → ℕ → PowerSeries ℚ) (g k : ℕ) :
    topSum C (g + 1) k = ∑ h ∈ range (g + 1),
      (((k + 2 * (g + 1 - h) + 1).choose (2 * (g + 1 - h) + 1) : ℚ) / (2 * (g + 1 : ℕ))) •
        ((if h = 0 then C 0 (k + 2 * (g + 1 - h) + 1) else 0) +
          topSum C h (k + 2 * (g + 1 - h) + 1) + topSum C h (k + 2 * (g + 1 - h))) := by
  rw [topSum]
  simp only [pathSum_succ, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hhg : h ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)
  simp only [mul_smul, ← Finset.smul_sum]
  congr 1
  simp only [add_smul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · -- the base term
    by_cases h0 : h = 0
    · subst h0
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun t _ => by simp]
      simp only [true_and, ite_true, one_smul, zero_add]
      congr 1
      omega
    · simp [h0]
  · -- labelled top vertex: `t ↦ t - 1`
    rw [Finset.sum_range_succ']
    simp only [show ¬ (1 ≤ 0) from by omega, ite_false, zero_smul, add_zero,
      show ∀ t : ℕ, 1 ≤ t + 1 from fun t => by omega, ite_true, Nat.add_sub_cancel]
    rw [sum_range_pathSum_smul (by omega), topSum]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 2
    omega
  · rw [sum_range_pathSum_smul (by omega), topSum]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 2
    omega

private theorem eq_topSum (C : ℕ → ℕ → PowerSeries ℚ)
    (hrec : ∀ g k : ℕ, 1 ≤ g → (2 * g : ℚ) • C g k = ∑ p ∈ Icc 1 g,
      (((k + 2 * p + 1).choose (2 * p + 1) : ℚ) • C (g - p) (k + 2 * p + 1) +
        ((k + 2 * p).choose (2 * p + 1) : ℚ) • C (g - p) (k + 2 * p))) :
    ∀ g k : ℕ, C (g + 1) k =
      topSum C (g + 1) k + (if 1 ≤ k then topSum C (g + 1) (k - 1) else 0) := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro k
  -- every lower genus, written uniformly
  have hlow : ∀ h ≤ g, ∀ K, 1 ≤ K →
      C h K = (if h = 0 then C 0 K else 0) + topSum C h K + topSum C h (K - 1) := by
    intro h hh K hK
    rcases h with _ | h
    · simp [topSum_zero]
    · rw [ih h (by omega) K]
      simp [hK]
  have hG : (2 * ((g + 1 : ℕ) : ℚ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero g))
  suffices H : (2 * ((g + 1 : ℕ) : ℚ)) • C (g + 1) k = (2 * ((g + 1 : ℕ) : ℚ)) •
      (topSum C (g + 1) k + (if 1 ≤ k then topSum C (g + 1) (k - 1) else 0)) by
    have := congrArg (fun x => (2 * ((g + 1 : ℕ) : ℚ))⁻¹ • x) H
    simpa only [inv_smul_smul₀ hG] using this
  -- `∑_{p=1}^{g+1} F p = ∑_{h<g+1} F (g + 1 - h)`
  have hre : ∀ F : ℕ → PowerSeries ℚ,
      ∑ p ∈ Icc 1 (g + 1), F p = ∑ h ∈ range (g + 1), F (g + 1 - h) := by
    intro F
    rw [Finset.range_eq_Ico, Finset.sum_Ico_reflect F 0 (Nat.le_succ _),
      show g + 1 + 1 - (g + 1) = 1 by omega, Nat.sub_zero, Finset.Ico_add_one_right_eq_Icc]
  rw [hrec (g + 1) k (by omega), hre, smul_add, topSum_succ, Finset.smul_sum]
  have hc : ∀ q : ℚ, (2 * ((g + 1 : ℕ) : ℚ)) * (q / (2 * ((g + 1 : ℕ) : ℚ))) = q := fun q => by
    rw [mul_comm, div_mul_cancel₀ q hG]
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun h hh => ?_
    have hh' : h ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)
    rw [show g + 1 - (g + 1 - h) = h by omega, hlow h hh' _ (by omega), smul_smul, hc,
      Nat.add_sub_cancel]
  · split_ifs with hk
    · rw [topSum_succ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hh' : h ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)
      rw [show g + 1 - (g + 1 - h) = h by omega, hlow h hh' _ (by omega), smul_smul, hc,
        show k - 1 + 2 * (g + 1 - h) + 1 = k + 2 * (g + 1 - h) by omega,
        show k - 1 + 2 * (g + 1 - h) = k + 2 * (g + 1 - h) - 1 by omega]
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [smul_zero]
      refine Finset.sum_eq_zero fun h hh => ?_
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp

/-- **The trisection recursion gives the glue-path series.** Let $C^{(k)}_g(z)$, for natural
numbers $g$ and $k$, be power series in $\mathbb{Q}[[z]]$ such that
$C^{(k)}_0(z) = \mathrm{Cat}(k - 1) \, z^{k-1} (1 - 4z)^{-(2k-1)/2}$ for every $k \ge 1$ and, for
every $g \ge 1$ and every $k$,

$$2g \, C^{(k)}_g(z) = \sum_{p=1}^{g} \left( \binom{k+2p+1}{2p+1} C^{(k+2p+1)}_{g-p}(z) +
\binom{k+2p}{2p+1} C^{(k+2p)}_{g-p}(z) \right).$$

Then, for every $g \ge 1$,

$$C^{(0)}_g(z) = \sum_{t=0}^{g-1} a^{(g)}_t \, \mathrm{Cat}(2g + t) \,
\frac{z^{2g+t}}{(1 - 4z)^{2g+t+1/2}}.$$

Here $\mathrm{Cat}(m) = \frac{1}{m+1}\binom{2m}{m}$ is the $m$-th Catalan number,
$(1 - 4z)^{-(2k-1)/2}$ and $(1 - 4z)^{-(n + 1/2)}$ are read as the $(2k - 1)$-st and the
$(2n + 1)$-st powers of the central binomial series $\sum_{j \ge 0} \binom{2j}{j} z^j$, and

$$a^{(g)}_t = \sum_{r=1}^{g} \sum_{(g_i)} \sum_{(t_i)} \prod_{i=1}^{r} \frac{1}{2 g_i}
\binom{2g + t + t_i - (2 g_{i-1} + (i - 1))}{2 (g_i - g_{i-1}) + 1},$$

where, for each $r$, the middle sum runs over the integer sequences
$0 = g_0 < g_1 < \dots < g_r = g$, the inner sum over the integer sequences $t_1, \dots, t_r$
with $t_1 = 1$, $t_r = r - t$ and $t_{i+1} - t_i \in \{0, 1\}$ for $1 \le i < r$, and the
differences $2g + t + t_i - (2 g_{i-1} + (i - 1))$ and $r - t$ are taken in the natural numbers.

Source: derived here, along the proof of Theorem 2 in [F. W. D. Huang and C. M. Reidys, *Shapes
of topological RNA structures* (Section 3, Lemma 2, equations (3.2) and (3.4), and the proof of
Theorem 2)][huang2014shapes], where $C^{(k)}_g$ is the generating function of unicellular maps of
genus $g$ with $k$ labelled vertices and the two hypotheses are the source's equations (3.4) and
(3.2), the latter with $\mathrm{Cat}$ as defined at the start of its Section 3 (p. 11). -/
theorem eq_gluePathFormula_of_trisection (C : ℕ → ℕ → PowerSeries ℚ)
    (h0 : ∀ k : ℕ, 1 ≤ k → C 0 k = PowerSeries.C (catalan (k - 1) : ℚ) *
      PowerSeries.X ^ (k - 1) * centralBinomSeries ^ (2 * k - 1))
    (hrec : ∀ g k : ℕ, 1 ≤ g → (2 * g : ℚ) • C g k = ∑ p ∈ Icc 1 g,
      (((k + 2 * p + 1).choose (2 * p + 1) : ℚ) • C (g - p) (k + 2 * p + 1) +
        ((k + 2 * p).choose (2 * p + 1) : ℚ) • C (g - p) (k + 2 * p)))
    {g : ℕ} (hg : 1 ≤ g) : C g 0 = gluePathFormula g := by
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  rw [eq_topSum C hrec g 0]
  simp only [show ¬ (1 ≤ 0) from by omega, ite_false, add_zero]
  rw [topSum, gluePathFormula]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← gluePathCoeff_eq_pathSum, h0 _ (by omega),
    show 2 * (g + 1) + t + 0 + 1 - 1 = 2 * (g + 1) + t by omega,
    show 2 * (2 * (g + 1) + t + 0 + 1) - 1 = 2 * (2 * (g + 1) + t) + 1 by omega,
    PowerSeries.smul_eq_C_mul, map_mul]
  ring

end MetaMathlibExt.UnicellularMap
