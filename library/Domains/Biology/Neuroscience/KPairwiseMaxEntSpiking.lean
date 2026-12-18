/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Discriminative.ExponentialFamilyFitting
public import Mathlib.Data.Fintype.Powerset

/-!
# Pairwise and K-pairwise laws for spiking patterns

For $n$ cells, a pattern is the set of cells firing in one bin.
We use indicators $x_i \in \{0,1\}$, with $x_i = 1$ exactly when cell $i$ fires, rather
than the spins $s_i = 2x_i - 1$ of Tkačik et al. In these coordinates the spin sum is $2K - n$,
where $K$ is the number of firing cells. Each unordered pair of cells is counted once.

K-pairwise laws are parameterized by real fields $h_i$ on the cells $i$, real couplings $J_{ij}$
on the pairs of cells $i < j$ and a real count potential $V(k)$ on the counts
$k \in \{0,\dots,n\}$: the K-pairwise law $q$ with these parameters gives each pattern $t$ the
mass $q(t) = e^{-E(t)}/Z$, where $|t|$ is the number of firing cells in $t$,
$-E(t) = \sum_{i \in t} h_i + \sum_{i, j \in t,\ i < j} J_{ij} + V(|t|)$ and $Z$ is the sum of
$e^{-E(u)}$ over all patterns $u$; pairwise laws are those with
$V = 0$. For real weights $p$ on the patterns, the moments of $p$ are its totals over the
patterns in which cell $i$ fires, for each $i$, in which cells $i$ and $j$ both fire, for each
pair $i < j$, and in which exactly $k$ cells fire, for each $k$; the first two kinds are its
pairwise moments. If $p$ is nonnegative at every pattern, sums to one and has the same moments
as a K-pairwise law $q$, then $H(p) \le H(q)$, with equality exactly when $p = q$, where
$H(r) = -\sum_t r(t) \log r(t)$ is the entropy in nats, with $t$ ranging over the patterns and
zero-mass terms zero; the same holds for a pairwise law $q$ and the pairwise moments alone. In
both results $p$ may be zero at some patterns.

If $p$ is positive at every pattern and sums to one, some pairwise law has the
same pairwise moments as $p$, and some K-pairwise law has the same moments as $p$. If $p$ sums
to one, real parameters $h$, $J$, $V$ with K-pairwise law $q$ maximize the mean log-likelihood
$\sum_t p(t) \log q(t)$, with $t$ ranging over the patterns, among all real parameters exactly
when $q$ has the same moments as $p$. Two choices of real fields and couplings whose pairwise
laws have the same pairwise moments are equal. For real $a$ and $b$, replacing every $h_i$ by
$h_i - a$ and every $V(k)$ by $V(k) + ak + b$ leaves the K-pairwise law unchanged.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.KPairwiseMaxEntSpiking

open Finset Cslib.MachineLearning.ExponentialFamily

/-- For a population of $n$ cells, a binary spike pattern is the subset of `Fin n` that fires
in one time bin. The empty subset is silence, also when $n = 0$.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, introduction to Eq. (1);
https://doi.org/10.1371/journal.pcbi.1003408. -/
abbrev Pattern (n : ℕ) := Finset (Fin n)

/-- Pairs of distinct cells in a population of size $n$ are indexed once each by $(i,j)$ with
$i < j$. There are no diagonal terms or independent reversed couplings.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eq. (19), with symmetric
couplings summed once per unordered pair; https://doi.org/10.1371/journal.pcbi.1003408. -/
abbrev CellPair (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

variable {n : ℕ}

/-- For a pattern $s$ of $n$ cells, its population spike count is its cardinality, an integer
from zero through $n$ inclusive.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (14)–(17),
with the spin sum recoded as $2K - n$, where $K$ is this spike count;
https://doi.org/10.1371/journal.pcbi.1003408. -/
def spikeCount (s : Pattern n) : Fin (n + 1) :=
  ⟨s.card, Nat.lt_succ_of_le (by simpa using s.card_le_univ)⟩

/-- For real fields $h$, real unordered-pair couplings $J$, and active set $s$ in a population
of $n$ cells, the pairwise score is the sum of $h_i$ over firing cells plus the sum of $J_{ij}$
over pairs $i < j$ whose cells both fire. The score is minus the pairwise energy.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eq. (19), in spike-indicator
coordinates; https://doi.org/10.1371/journal.pcbi.1003408. -/
noncomputable def pairwiseScore (h : Fin n → ℝ) (J : CellPair n → ℝ) (s : Pattern n) : ℝ :=
  (∑ i ∈ s, h i) + ∑ e : CellPair n, if e.val.1 ∈ s ∧ e.val.2 ∈ s then J e else 0

/-- For real fields $h$, unordered-pair couplings $J$, and a real potential $V$ on counts
$0,\dots,n$, the energy of an active set $s$ is minus the pairwise score minus $V(|s|)$.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eq. (20), in spike-indicator
coordinates; https://doi.org/10.1371/journal.pcbi.1003408. -/
noncomputable def energy (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ)
    (s : Pattern n) : ℝ := -(pairwiseScore h J s + V (spikeCount s))

/-- For $n$ cells with real fields $h$, pair couplings $J$ and count potential $V$, the
partition function is the sum of $\exp(-E(s))$ over all subsets of the cells, including silence.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(3), (20);
https://doi.org/10.1371/journal.pcbi.1003408. -/
noncomputable def partition (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ) : ℝ :=
  ∑ s : Pattern n, Real.exp (-energy h J V s)

/-- For every finite population and real fields $h$, unordered-pair couplings $J$, and count
potential $V$, the K-pairwise mass of pattern $s$ is $\exp(-E(s))/Z$, where
$-E(s) = \sum_{i \in s} h_i + \sum_{i < j \in s} J_{ij} + V(|s|)$
and $Z$ sums this exponential over all patterns.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4), (20),
in spike-indicator coordinates; https://doi.org/10.1371/journal.pcbi.1003408. -/
noncomputable def kPairwiseLaw (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ) :
    Pattern n → ℝ := Real.softmax (fun s => -energy h J V s)

/-- For $n$ cells with real fields $h$ and unordered-pair couplings $J$, the pairwise law is
the K-pairwise law with zero count potential: the mass is proportional to the exponential of
the sum of the fields of active cells and the couplings of coactive pairs.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eq. (19), in spike-indicator
coordinates; https://doi.org/10.1371/journal.pcbi.1003408. -/
noncomputable def pairwiseLaw (h : Fin n → ℝ) (J : CellPair n → ℝ) : Pattern n → ℝ :=
  kPairwiseLaw h J (fun _ => 0)

/-- For any $n$ and real parameters $h,J,V$, the partition function is strictly positive.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (3), (20);
positivity derived here; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem partition_pos (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ) :
    0 < partition h J V := Real.sum_exp_pos _

/-- For any $n$, real parameters $h,J,V$, and pattern $s$, its K-pairwise mass is positive.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1), (20);
positivity derived here; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem kPairwiseLaw_pos (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ)
    (s : Pattern n) : 0 < kPairwiseLaw h J V s := Real.softmax_pos _ _

/-- For any $n$ and real parameters $h,J,V$, the K-pairwise masses sum to one over all patterns.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(3), (20);
https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem sum_kPairwiseLaw (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ) :
    ∑ s, kPairwiseLaw h J V s = 1 := Real.sum_softmax _

/-- For any real pattern weights $p,q$ on $n$ cells, this means that the total weights of
patterns containing $i$ agree for every cell $i$, and those containing both ends of $e$ agree
for every pair $e$. For probability laws these are the first and second spike-indicator moments.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (4), (19), in
spike-indicator coordinates; https://doi.org/10.1371/journal.pcbi.1003408. -/
def MatchPairwise (p q : Pattern n → ℝ) : Prop :=
  (∀ i : Fin n, (∑ s : Pattern n with i ∈ s, p s) = ∑ s : Pattern n with i ∈ s, q s) ∧
    ∀ e : CellPair n, (∑ s : Pattern n with e.val.1 ∈ s ∧ e.val.2 ∈ s, p s) =
      ∑ s : Pattern n with e.val.1 ∈ s ∧ e.val.2 ∈ s, q s

/-- For any real weights $p$ on the patterns of $n$ cells and count $k \in \{0,\dots,n\}$, the count
mass is the sum of $p(s)$ over patterns of size $k$. For a probability law it is the probability
that exactly $k$ cells fire.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (14)–(17), (20);
https://doi.org/10.1371/journal.pcbi.1003408. -/
noncomputable def countMass (p : Pattern n → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ s : Pattern n with spikeCount s = k, p s

/-- For any $n$ and any real pattern weights $p$, the mass at count zero is the weight of
the empty (all-silent) pattern, with no normalization assumption.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, “Entropy”, immediately before
Eq. (30); extension to arbitrary real weights derived here;
https://doi.org/10.1371/journal.pcbi.1003408. -/
@[simp] theorem countMass_zero (p : Pattern n → ℝ) : countMass p 0 = p ∅ := by
  have hz (s : Pattern n) : spikeCount s = 0 ↔ s = ∅ := by
    rw [Fin.ext_iff]; exact Finset.card_eq_zero
  simp [countMass, Finset.sum_filter, hz]

private abbrev SpikeIndex (n : ℕ) := Fin n ⊕ (CellPair n ⊕ Fin (n + 1))

private noncomputable def stats (s : Pattern n) : SpikeIndex n → ℝ :=
  Sum.elim (fun i => if i ∈ s then 1 else 0) (Sum.elim
    (fun e => if e.val.1 ∈ s ∧ e.val.2 ∈ s then 1 else 0)
    (fun k => if spikeCount s = k then 1 else 0))

private theorem stats_law (g : SpikeIndex n → ℝ) : density 1 stats g =
    kPairwiseLaw (fun i => g (.inl i)) (fun e => g (.inr (.inl e)))
      (fun k => g (.inr (.inr k))) := by
  rw [density_one_eq_softmax]
  unfold kPairwiseLaw
  congr 1
  funext s
  simp [energy, pairwiseScore, dotProduct, Fintype.sum_sum_type, stats, mul_ite, add_assoc]

private theorem stats_match (p q : Pattern n → ℝ) :
    (∀ i, (fun s => stats s i) ⬝ᵥ p = (fun s => stats s i) ⬝ᵥ q) ↔
      MatchPairwise p q ∧ ∀ k, countMass p k = countMass q k := by
  simp only [Sum.forall, stats, Sum.elim_inl, Sum.elim_inr, dotProduct, ite_mul, one_mul, zero_mul,
    MatchPairwise, countMass, sum_filter]
  tauto

private noncomputable def pairStats (s : Pattern n) : Fin n ⊕ CellPair n → ℝ :=
  Sum.elim (fun i => stats s (.inl i)) (fun e => stats s (.inr (.inl e)))

private theorem pairStats_law (g : Fin n ⊕ CellPair n → ℝ) : density 1 pairStats g =
    pairwiseLaw (fun i => g (.inl i)) (fun e => g (.inr e)) := by
  rw [density_one_eq_softmax]
  unfold pairwiseLaw kPairwiseLaw
  congr 1; funext s
  simp [energy, pairwiseScore, dotProduct, Fintype.sum_sum_type, stats, pairStats, mul_ite]

private theorem pairStats_match (p q : Pattern n → ℝ) :
    (∀ i, (fun s => pairStats s i) ⬝ᵥ p = (fun s => pairStats s i) ⬝ᵥ q) ↔ MatchPairwise p q := by
  simp only [Sum.forall, pairStats, stats, Sum.elim_inl, Sum.elim_inr, dotProduct, ite_mul,
    one_mul, zero_mul, MatchPairwise, sum_filter]

/-- For $n$ cells, real fields $h_i$ on the cells $i$, real couplings $J_{ij}$ on the pairs of
cells $i < j$, and a real count potential $V(k)$ on the counts $k \in \{0,\dots,n\}$, let $q$
be the K-pairwise law with these parameters. If real pattern masses
$p$ are nonnegative, sum to one, and match $q$ in all single-cell firing probabilities, all
distinct pair co-firing probabilities, and all spike-count masses,
$\sum_{|s| = k} p(s) = \sum_{|s| = k} q(s)$ for $0 \le k \le n$,
where $|s|$ is the number of firing cells in pattern $s$, then
$H(p) \le H(q)$ with equality exactly when $p = q$, where $H(r) = -\sum_s r(s) \log r(s)$ is
the entropy in nats, with zero-mass terms zero; $p$ need not have full support. The conclusion
concerns the law, not uniqueness of its parameters.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4), (20);
equality case derived by Gibbs' inequality; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem kPairwiseLaw_maxEntropy (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ)
    (p : Pattern n → ℝ) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (hm : MatchPairwise p (kPairwiseLaw h J V))
    (hc : ∀ k, countMass p k = countMass (kPairwiseLaw h J V) k) :
    (∑ s, Real.negMulLog (p s)) ≤ ∑ s, Real.negMulLog (kPairwiseLaw h J V s) ∧
      ((∑ s, Real.negMulLog (p s)) = ∑ s, Real.negMulLog (kPairwiseLaw h J V s) ↔
        p = kPairwiseLaw h J V) := by
  let g : SpikeIndex n → ℝ := Sum.elim h (Sum.elim J V)
  have opt := density_maxEntropy stats g p hp hs
  simp only [mean_apply_eq_dotProduct, stats_law, g, Sum.elim_inl, Sum.elim_inr] at opt
  exact opt ((stats_match _ _).2 ⟨hm, hc⟩)

/-- For $n$ cells with real fields $h$ and real unordered-pair couplings $J$, a nonnegative
pattern law $p$ of total mass one matching the pairwise law's single-cell and pair firing
probabilities has no greater entropy in nats. Equality holds exactly at the pairwise law,
without any synchrony-count constraint or strict positivity hypothesis on $p$.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4), (19);
equality case derived by Gibbs' inequality; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem pairwiseLaw_maxEntropy (h : Fin n → ℝ) (J : CellPair n → ℝ) (p : Pattern n → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1) (hm : MatchPairwise p (pairwiseLaw h J)) :
    (∑ s, Real.negMulLog (p s)) ≤ ∑ s, Real.negMulLog (pairwiseLaw h J s) ∧
      ((∑ s, Real.negMulLog (p s)) = ∑ s, Real.negMulLog (pairwiseLaw h J s) ↔
        p = pairwiseLaw h J) := by
  let g : Fin n ⊕ CellPair n → ℝ := Sum.elim h J
  have opt := density_maxEntropy pairStats g p hp hs
  simp only [mean_apply_eq_dotProduct, pairStats_law, g, Sum.elim_inl, Sum.elim_inr] at opt
  exact opt ((pairStats_match _ _).2 hm)

/-- For any $n$, real $h$, $J$, $V$, and real $a$, $b$, replacing $V(k)$ by $V(k) + a k + b$
and every field $h_i$ by $h_i - a$ leaves the normalized K-pairwise law unchanged at every
pattern. A linear shift of the potential alone is not asserted to preserve the law.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Methods, “Parametrization
of the K-pairwise model”, affine part in 0/1 coordinates;
https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem kPairwiseLaw_affine_gauge (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ)
    (a b : ℝ) : kPairwiseLaw (fun i => h i - a) J (fun k => V k + a * (k.val : ℝ) + b) =
      kPairwiseLaw h J V := by
  have shift (s : Pattern n) :
      -energy (fun i => h i - a) J (fun k => V k + a * (k.val : ℝ) + b) s =
      -energy h J V s + b := by
    simp only [energy, neg_neg, pairwiseScore, sum_sub_distrib, sum_const, nsmul_eq_mul, spikeCount]
    ring
  funext s
  simpa only [kPairwiseLaw, shift] using Real.softmax_add_const (fun t => -energy h J V t) b s

/-- Fix $n$, real fields $h$, real pair couplings $J$ and a real count potential $V$, and
let $q$ be the K-pairwise law, $q(t) \propto e^{-E(t)}$ with energy $E$. If $i$ is not in
the set $s$ of cells firing among the other $n - 1$, the conditional probability that $i$
fires given all the other cells is $q(s \cup \{i\}) / (q(s \cup \{i\}) + q(s))$. It is the
logistic function of $h_i$ plus the couplings from $i$ to cells in $s$, plus
$V(|s|+1) - V(|s|)$. With $V = 0$ the argument reduces to $h_i$ plus the couplings from $i$ to
cells in $s$. The other cells' states are fixed, not marginalized.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (19)–(20), (25)–(26).
The sigmoid argument here is the Gibbs log odds, $E(\text{silent}) - E(\text{firing})$; it is
**−2 times** the effective field printed in Eq. (25), p. 10. Derived directly from the two
Gibbs masses; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem conditional_spike_probability (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ)
    (i : Fin n) (s : Pattern n) (hi : i ∉ s) :
    kPairwiseLaw h J V (insert i s) / (kPairwiseLaw h J V (insert i s) + kPairwiseLaw h J V s) =
      Real.sigmoid (h i + (∑ e : CellPair n, if (e.val.1 = i ∧ e.val.2 ∈ s) ∨
        (e.val.1 ∈ s ∧ e.val.2 = i) then J e else 0) + V (spikeCount (insert i s)) -
        V (spikeCount s)) := by
  let incident (e : CellPair n) : ℝ := if (e.val.1 = i ∧ e.val.2 ∈ s) ∨
    (e.val.1 ∈ s ∧ e.val.2 = i) then J e else 0
  have splitPair (e : CellPair n) :
      (if e.val.1 ∈ insert i s ∧ e.val.2 ∈ insert i s then J e else 0) =
        (if e.val.1 ∈ s ∧ e.val.2 ∈ s then J e else 0) + incident e := by
    have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property
    simp only [incident, mem_insert]
    split_ifs <;> grind
  let d := h i + (∑ e, incident e) + V (spikeCount (insert i s)) - V (spikeCount s)
  have hd : energy h J V s - energy h J V (insert i s) = d := by
    simp only [energy, pairwiseScore, sum_insert hi, splitPair, sum_add_distrib, d]
    ring
  let q := kPairwiseLaw h J V
  have hq (t : Pattern n) : 0 < q t := kPairwiseLaw_pos h J V t
  have odds : q s / q (insert i s) = Real.exp (-d) := by
    rw [← Real.exp_log (div_pos (hq s) (hq (insert i s))),
      Real.log_div (hq s).ne' (hq (insert i s)).ne']
    congr 1
    simp only [q, kPairwiseLaw, Real.log_softmax]
    linarith [hd]
  change q (insert i s) / (q (insert i s) + q s) = Real.sigmoid d
  rw [Real.sigmoid_def, ← odds]
  field_simp [(hq (insert i s)).ne', (add_pos (hq (insert i s)) (hq s)).ne']

/-- In a population of any finite size $n$, every strictly positive pattern law $p$ of total
mass one admits real fields, pair couplings, and count potentials whose K-pairwise law matches
all its first moments, distinct-pair moments, and count probabilities. In particular, $p$ may
be any full-support witness for the measured moments, not necessarily the empirical law itself.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4), (20);
full-support fitting conclusion derived here; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem exists_kPairwiseLaw_fit (p : Pattern n → ℝ) (hp : ∀ s, 0 < p s) (hs : ∑ s, p s = 1) :
    ∃ h J V, MatchPairwise p (kPairwiseLaw h J V) ∧
      ∀ k, countMass p k = countMass (kPairwiseLaw h J V) k := by
  obtain ⟨g,hg⟩ := exists_density_fit stats p hp hs
  simp only [mean_apply_eq_dotProduct, stats_law] at hg
  exact ⟨_, _, _, (stats_match _ _).mp hg⟩

/-- For any $n$, fixed real $h,J,V$, and weights $p$ on patterns of total mass one, the
K-pairwise law maximizes the mean log-likelihood over all other fields, distinct-pair couplings
and count potentials if and only if it matches every first, second and count moment of $p$.
For empirical frequencies this is maximum likelihood. Redundant parameters are allowed.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (4), (19)–(20);
converse by differentiating the log-partition; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem kPairwiseLikelihood_max_iff (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ)
    (p : Pattern n → ℝ) (hp : ∑ s, p s = 1) :
    (∀ h' J' V', (∑ s, p s * Real.log (kPairwiseLaw h' J' V' s)) ≤
      ∑ s, p s * Real.log (kPairwiseLaw h J V s)) ↔
      MatchPairwise p (kPairwiseLaw h J V) ∧
        ∀ k, countMass p k = countMass (kPairwiseLaw h J V) k := by
  let pack (u : Fin n → ℝ) (w : CellPair n → ℝ) (v : Fin (n + 1) → ℝ) : SpikeIndex n → ℝ :=
    Sum.elim u (Sum.elim w v)
  have eqv := likelihood_max_iff_match stats (pack h J V) p hp
  simp only [mean_apply_eq_dotProduct] at eqv
  rw [stats_match] at eqv
  simp only [stats_law, pack, Sum.elim_inl, Sum.elim_inr] at eqv
  constructor
  · intro hall; exact eqv.mp (fun g => hall _ _ _)
  · intro hm h' J' V'; exact eqv.mpr hm (pack h' J' V')

/-- For a population of any finite size, if the single-cell and pairwise firing probabilities
are realized by positive pattern masses $p$ summing to one, some pairwise model matches them.
No constraint on the fitted population-count distribution is imposed.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4), (19);
full-support fitting conclusion derived here; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem exists_pairwiseLaw_fit (p : Pattern n → ℝ) (hp : ∀ s, 0 < p s) (hs : ∑ s, p s = 1) :
    ∃ h J, MatchPairwise p (pairwiseLaw h J) := by
  obtain ⟨g,hg⟩ := exists_density_fit pairStats p hp hs
  simp only [mean_apply_eq_dotProduct, pairStats_law] at hg
  exact ⟨_, _, (pairStats_match _ _).1 hg⟩

/-- For $n$ cells, two pairwise laws with the same single-cell and distinct-pair firing
probabilities have identical real fields and unordered-pair couplings. There is no count
potential in this assertion. Populations with no pairs are included.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, after Eq. (4) and Eq. (19);
identification in 0/1 coordinates derived here; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem pairwise_parameters_eq {h u : Fin n → ℝ} {J W : CellPair n → ℝ}
    (hm : MatchPairwise (pairwiseLaw h J) (pairwiseLaw u W)) : h = u ∧ J = W := by
  have hm' : MatchPairwise (pairwiseLaw u W) (pairwiseLaw h J) :=
    ⟨fun i => (hm.1 i).symm, fun e => (hm.2 e).symm⟩
  have a := pairwiseLaw_maxEntropy u W (pairwiseLaw h J) (fun s => (kPairwiseLaw_pos _ _ _ s).le)
    (sum_kPairwiseLaw _ _ _) hm
  have b := pairwiseLaw_maxEntropy h J (pairwiseLaw u W) (fun s => (kPairwiseLaw_pos _ _ _ s).le)
    (sum_kPairwiseLaw _ _ _) hm'
  have he := a.2.mp (le_antisymm a.1 b.1)
  have shift (s : Pattern n) := congrArg Real.log (congrFun he s)
  simp only [pairwiseLaw, kPairwiseLaw, Real.log_softmax, energy, neg_neg, add_zero] at shift
  have anchor := shift ∅
  have empty (h : Fin n → ℝ) (J : CellPair n → ℝ) : pairwiseScore h J ∅ = 0 := by
    simp [pairwiseScore]
  rw [empty, empty] at anchor
  have score (s : Pattern n) : pairwiseScore h J s = pairwiseScore u W s := by
    linarith [shift s]
  have one (h : Fin n → ℝ) (J : CellPair n → ℝ) (i : Fin n) : pairwiseScore h J {i} = h i := by
    have noPair (e : CellPair n) :
        ¬(e.val.1 ∈ ({i} : Pattern n) ∧ e.val.2 ∈ ({i} : Pattern n)) := by
      simp only [mem_singleton]; intro ⟨h₁,h₂⟩; exact (ne_of_lt e.property) (h₁.trans h₂.symm)
    simp only [pairwiseScore, sum_singleton, ite_eq_right (noPair _), sum_const_zero, add_zero]
  have fields : h = u := funext fun i => by simpa only [one] using score {i}
  refine ⟨fields, funext fun e => ?_⟩
  have active (t : CellPair n) : (t.val.1 ∈ ({e.val.1, e.val.2} : Pattern n) ∧
      t.val.2 ∈ ({e.val.1, e.val.2} : Pattern n)) ↔ t = e := by
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx,hy⟩
      have he' := e.property
      have ht := t.property
      apply Subtype.ext
      apply Prod.ext <;> grind
    · rintro rfl; simp
  have both := score {e.val.1, e.val.2}
  simpa only [pairwiseScore, active, Fintype.sum_ite_eq', fields, add_right_inj] using both

end Domains.Biology.Neuroscience.KPairwiseMaxEntSpiking
