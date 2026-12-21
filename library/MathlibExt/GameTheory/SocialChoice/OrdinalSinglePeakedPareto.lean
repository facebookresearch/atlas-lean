/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Fintype.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

/-!
# Ontoness, unanimity and Pareto optimality on single-peaked domains

We define weak Pareto optimality for rules on ordinal single-peaked preferences on a closed real
interval `[a, b]` (`MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked.Rule`). With at least
one voter, a rule is weakly Pareto optimal exactly when it is Pareto optimal, and exactly when at
every profile it chooses a point between the smallest and the largest reported peak. A
strategy-proof rule is onto `[a, b]` exactly when it is unanimous, and, with at least one voter,
exactly when it is Pareto optimal.

The proofs for strategy-proof rules change the reports one voter at a time and apply
strategy-proofness at each change. To bound the outcome below by a point `q` that is at most every
reported peak, the changes start from the profile in which every voter reports the preference with
peak `q` that prefers every point at most `q` to every point above `q`; the upper bound is
symmetric.

## References

* [J. A. Weymark, *A unified approach to strategy-proofness for single-peaked preferences*
  (§2, Lemma 1 and footnote 5, p. 533; §3, p. 535; §4, p. 536; §5, Theorem 3,
  p. 544)][weymark2011unified], for alternatives forming any subset of the real line. As in
  `MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked`, we use a closed real interval; the
  forms for every rule, for the strong notion `Rule.IsParetoOptimal` and for an empty electorate
  are derived here.
* [Y. Shoham and K. Leyton-Brown, *Multiagent Systems: Algorithmic, Game-Theoretic, and Logical
  Foundations* (Definition 9.4.5, p. 263)][shoham2010multiagent], for weak Pareto efficiency of
  social choice functions.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked

variable {a b : ℝ}

/-- The single-peaked preference on `[a, b]` with peak `q` and utility `x - a` for `x ≤ q` and
`a - x` for `q < x`. -/
private noncomputable def leftLeaning (q : Set.Icc a b) : OrdinalSinglePeaked a b where
  order := Preorder.lift fun x : Set.Icc a b => if x ≤ q then (x : ℝ) - a else a - x
  total := ⟨fun _ _ => le_total _ _⟩
  peak := q
  lt_of_lt_of_le_peak := by
    intro x y hxy hyq
    change (if x ≤ q then (x : ℝ) - a else a - x) < if y ≤ q then (y : ℝ) - a else a - y
    rw [ite_eq_left (hxy.le.trans hyq), ite_eq_left hyq]
    exact sub_lt_sub_right (Subtype.coe_lt_coe.mpr hxy) _
  lt_of_peak_le_of_lt := by
    intro x y hqx hxy
    change (if y ≤ q then (y : ℝ) - a else a - y) < if x ≤ q then (x : ℝ) - a else a - x
    rw [ite_eq_right (hqx.trans_lt hxy).not_ge]
    have hxy' : (x : ℝ) < y := Subtype.coe_lt_coe.mpr hxy
    split_ifs
    · linarith [x.2.1]
    · linarith

/-- Under `leftLeaning q`, every point at most `q` is strictly preferred to every point above
`q`. -/
private theorem leftLeaning_lt {q y z : Set.Icc a b} (hz : z ≤ q) (hy : q < y) :
    (leftLeaning q).order.lt y z := by
  change (if y ≤ q then (y : ℝ) - a else a - y) < if z ≤ q then (z : ℝ) - a else a - z
  rw [ite_eq_right hy.not_ge, ite_eq_left hz]
  have hqy : (q : ℝ) < y := Subtype.coe_lt_coe.mpr hy
  linarith [q.2.1, z.2.1]

/-- The single-peaked preference on `[a, b]` with peak `q` and utility `b - x` for `q ≤ x` and
`x - b` for `x < q`. -/
private noncomputable def rightLeaning (q : Set.Icc a b) : OrdinalSinglePeaked a b where
  order := Preorder.lift fun x : Set.Icc a b => if q ≤ x then b - (x : ℝ) else x - b
  total := ⟨fun _ _ => le_total _ _⟩
  peak := q
  lt_of_lt_of_le_peak := by
    intro x y hxy hyq
    change (if q ≤ x then b - (x : ℝ) else x - b) < if q ≤ y then b - (y : ℝ) else y - b
    rw [ite_eq_right (hxy.trans_le hyq).not_ge]
    have hxy' : (x : ℝ) < y := Subtype.coe_lt_coe.mpr hxy
    split_ifs
    · linarith [y.2.2]
    · linarith
  lt_of_peak_le_of_lt := by
    intro x y hqx hxy
    change (if q ≤ y then b - (y : ℝ) else y - b) < if q ≤ x then b - (x : ℝ) else x - b
    rw [ite_eq_left (hqx.trans hxy.le), ite_eq_left hqx]
    exact sub_lt_sub_left (Subtype.coe_lt_coe.mpr hxy) _

/-- Under `rightLeaning q`, every point at least `q` is strictly preferred to every point below
`q`. -/
private theorem rightLeaning_lt {q y z : Set.Icc a b} (hy : y < q) (hz : q ≤ z) :
    (rightLeaning q).order.lt y z := by
  change (if q ≤ y then b - (y : ℝ) else y - b) < if q ≤ z then b - (z : ℝ) else z - b
  rw [ite_eq_right hy.not_ge, ite_eq_left hz]
  have hyq : (y : ℝ) < q := Subtype.coe_lt_coe.mpr hy
  linarith [q.2.2, z.2.2]

namespace Rule

variable {V : Type*} [Finite V]

/-- **Weak Pareto optimality on the single-peaked domain.** For a finite electorate $V$, a rule
$f$, which maps each profile $P = (P_i)_{i \in V}$ of ordinal single-peaked preferences on the
interval $[a, b]$ to a point $f(P)$ of $[a, b]$, is weakly Pareto optimal when at no profile $P$
is there an alternative $y \in [a, b]$ that every voter $i$ strictly prefers, under $P_i$, to
the outcome $f(P)$.

Sources:
- [J. A. Weymark, *A unified approach to strategy-proofness for single-peaked preferences*
  (§2, p. 533, the definitions of a Pareto optimal alternative and of a Pareto efficient social
  choice function, with footnote 5)][weymark2011unified], where the alternatives form any subset
  of the real line.
- [Y. Shoham and K. Leyton-Brown, *Multiagent Systems: Algorithmic, Game-Theoretic, and Logical
  Foundations* (Definition 9.4.5, p. 263)][shoham2010multiagent], for social choice functions on
  strict preference orders over a finite set of outcomes. -/
def IsWeaklyParetoOptimal (f : Rule V a b) : Prop :=
  ∀ P : V → OrdinalSinglePeaked a b, ¬ ∃ y, ∀ i, (P i).order.lt (f P) y

/-- At a profile, a point between the smallest and the largest reported peak admits no Pareto
improvement. -/
private theorem not_exists_pareto_improvement [Nonempty V] (P : V → OrdinalSinglePeaked a b)
    {x : Set.Icc a b} (hlo : (⨅ i, ((P i).peak : ℝ)) ≤ x)
    (hhi : (x : ℝ) ≤ ⨆ i, ((P i).peak : ℝ)) :
    ¬ ∃ y, (∀ i, (P i).order.le x y) ∧ ∃ i, (P i).order.lt x y := by
  rintro ⟨y, hle, i, hlt⟩
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · obtain ⟨j, hj⟩ : ∃ j, ((P j).peak : ℝ) = ⨆ i, ((P i).peak : ℝ) := exists_eq_ciSup_of_finite
    have hxj : x ≤ (P j).peak := Subtype.coe_le_coe.mp (hj ▸ hhi)
    exact (((P j).order.lt_iff_le_not_ge _ _).mp ((P j).lt_of_lt_of_le_peak hyx hxj)).2 (hle j)
  · exact @lt_irrefl _ (P i).order _ hlt
  · obtain ⟨j, hj⟩ : ∃ j, ((P j).peak : ℝ) = ⨅ i, ((P i).peak : ℝ) := exists_eq_ciInf_of_finite
    have hjx : (P j).peak ≤ x := Subtype.coe_le_coe.mp (hj ▸ hlo)
    exact (((P j).order.lt_iff_le_not_ge _ _).mp ((P j).lt_of_peak_le_of_lt hjx hxy)).2 (hle j)

/-- At a profile, a point that no alternative strictly improves for every voter lies between the
smallest and the largest reported peak. -/
private theorem iInf_peak_le_and_le_iSup_peak [Nonempty V] (P : V → OrdinalSinglePeaked a b)
    {x : Set.Icc a b} (h : ¬ ∃ y, ∀ i, (P i).order.lt x y) :
    (⨅ i, ((P i).peak : ℝ)) ≤ x ∧ (x : ℝ) ≤ ⨆ i, ((P i).peak : ℝ) := by
  constructor
  · by_contra hlt
    obtain ⟨j, hj⟩ : ∃ j, ((P j).peak : ℝ) = ⨅ i, ((P i).peak : ℝ) := exists_eq_ciInf_of_finite
    refine h ⟨(P j).peak, fun i => (P i).lt_of_lt_of_le_peak ?_ ?_⟩
    · exact Subtype.coe_lt_coe.mp (hj ▸ not_le.mp hlt)
    · exact Subtype.coe_le_coe.mp
        (hj ▸ ciInf_le (Finite.bddBelow_range fun i => ((P i).peak : ℝ)) i)
  · by_contra hlt
    obtain ⟨j, hj⟩ : ∃ j, ((P j).peak : ℝ) = ⨆ i, ((P i).peak : ℝ) := exists_eq_ciSup_of_finite
    refine h ⟨(P j).peak, fun i => (P i).lt_of_peak_le_of_lt ?_ ?_⟩
    · exact Subtype.coe_le_coe.mp
        (hj ▸ le_ciSup (Finite.bddAbove_range fun i => ((P i).peak : ℝ)) i)
    · exact Subtype.coe_lt_coe.mp (hj ▸ not_le.mp hlt)

omit [Finite V] in
/-- With at least one voter, an alternative that every voter strictly prefers is a Pareto
improvement. -/
private theorem not_exists_strict_improvement [Nonempty V] (P : V → OrdinalSinglePeaked a b)
    {x : Set.Icc a b} (h : ¬ ∃ y, (∀ i, (P i).order.le x y) ∧ ∃ i, (P i).order.lt x y) :
    ¬ ∃ y, ∀ i, (P i).order.lt x y := by
  rintro ⟨y, hy⟩
  obtain ⟨i⟩ := ‹Nonempty V›
  exact h ⟨y, fun j => @le_of_lt _ (P j).order _ _ (hy j), i, hy i⟩

/-- **Weak and strong Pareto optimality coincide on the single-peaked domain.** For a finite
nonempty electorate $V$ and any rule $f$ on ordinal single-peaked preferences on $[a, b]$, $f$ is
weakly Pareto optimal (at no profile is there an alternative that every voter strictly prefers to
the outcome) if and only if it is Pareto optimal (at no profile is there an alternative that every
voter weakly prefers to the outcome and some voter strictly prefers).

Source: [J. A. Weymark, *A unified approach to strategy-proofness for single-peaked preferences*
(§2, p. 533, footnote 5)][weymark2011unified], which notes that on the single-peaked domain the
weakly and the strongly Pareto optimal alternatives coincide, for alternatives forming any subset
of the real line; this theorem is the case of the interval $[a, b]$, and its proof is derived
here. -/
theorem isWeaklyParetoOptimal_iff_isParetoOptimal [Nonempty V] (f : Rule V a b) :
    IsWeaklyParetoOptimal f ↔ IsParetoOptimal f :=
  ⟨fun h P => not_exists_pareto_improvement P (iInf_peak_le_and_le_iSup_peak P (h P)).1
      (iInf_peak_le_and_le_iSup_peak P (h P)).2,
    fun h P => not_exists_strict_improvement P (h P)⟩

/-- **Pareto optimality on the single-peaked domain via the extreme peaks.** For a finite
nonempty electorate $V$ and any rule $f$ on ordinal single-peaked preferences on $[a, b]$, $f$ is
Pareto optimal (at no profile is there an alternative that every voter weakly prefers to the
outcome and some voter strictly prefers) if and only if at every profile $P$ the outcome lies
between the smallest and the largest reported peak:
$\min_{i \in V} p_i \le f(P) \le \max_{i \in V} p_i$, where $p_i$ is the peak of $P_i$.

Source: [J. A. Weymark, *A unified approach to strategy-proofness for single-peaked preferences*
(§4, p. 536, and the end of the proof of Theorem 3, §5, p. 544)][weymark2011unified]: on p. 536
the source states the equivalence for the weak notion and for rules whose outcome depends only on
the reported peaks, and on p. 544 it shows that an outcome between the extreme peaks admits no
improvement for all voters. The equivalence for every rule, and for the strong notion through the
coincidence of the two notions, is derived here. -/
theorem isParetoOptimal_iff_iInf_peak_le_and_le_iSup_peak [Nonempty V] (f : Rule V a b) :
    IsParetoOptimal f ↔ ∀ P : V → OrdinalSinglePeaked a b,
      (⨅ i, ((P i).peak : ℝ)) ≤ f P ∧ (f P : ℝ) ≤ ⨆ i, ((P i).peak : ℝ) :=
  ⟨fun h P => iInf_peak_le_and_le_iSup_peak P (not_exists_strict_improvement P (h P)),
    fun h P => not_exists_pareto_improvement P (h P).1 (h P).2⟩

/-- Changing the reports one voter at a time from the profile `Q` to the profile `P`: a property
of the outcome that holds at `Q`, and that each change of one voter's report from the one in `Q`
to the one in `P` keeps, holds at `P`. -/
private theorem of_change_reports [DecidableEq V] {C : Set.Icc a b → Prop} (f : Rule V a b)
    (P Q : V → OrdinalSinglePeaked a b) (hQ : C (f Q))
    (hstep : ∀ (R : V → OrdinalSinglePeaked a b) (i : V), R i = Q i → C (f R) →
      C (f (Function.update R i (P i)))) : C (f P) := by
  classical
  have := Fintype.ofFinite V
  have key : ∀ s : Finset V, C (f (s.piecewise P Q)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rwa [Finset.piecewise_empty]
    | insert i s hi ih =>
      rw [Finset.piecewise_insert]
      exact hstep _ i (Finset.piecewise_eq_of_notMem _ _ _ hi) ih
  simpa [Finset.piecewise_univ] using key Finset.univ

omit [Finite V] in
/-- Changing voter `i`'s report leaves the other voters' reports unchanged. -/
private theorem eqOn_update [DecidableEq V] (R : V → OrdinalSinglePeaked a b) (i : V)
    (p : OrdinalSinglePeaked a b) : Set.EqOn (Function.update R i p) R {i}ᶜ :=
  fun _ hj => Function.update_of_ne (Set.mem_compl_singleton_iff.mp hj) _ _

/-- **Unanimous single-peaked rules are onto.** For a finite electorate $V$, possibly empty, and
any rule $f$ on ordinal single-peaked preferences on $[a, b]$, strategy-proof or not, if $f$ is
unanimous (whenever every voter's peak is $p$, the outcome is $p$), then $f$ is onto $[a, b]$
(every point of $[a, b]$ is the outcome at some profile).

Source: derived here. -/
theorem IsUnanimous.surjective {f : Rule V a b} (hu : IsUnanimous f) :
    Function.Surjective f :=
  fun p => ⟨fun _ => leftLeaning p, hu _ p fun _ => rfl⟩

/-- A strategy-proof onto rule is unanimous. -/
private theorem IsStrategyProof.isUnanimous_of_surjective {f : Rule V a b}
    (hf : IsStrategyProof f) (hs : Function.Surjective f) : IsUnanimous f := by
  classical
  intro P p hp
  obtain ⟨Q, hQ⟩ := hs p
  refine of_change_reports (C := (· = p)) f P Q hQ fun R i _ hR => ?_
  by_contra hz
  have h := hf (Function.update R i (P i)) i R (eqOn_update R i (P i))
  rw [Function.update_self, hR] at h
  have hlt := (P i).lt_peak (x := f (Function.update R i (P i))) (by rwa [hp i])
  rw [hp i] at hlt
  exact h hlt

/-- A strategy-proof unanimous rule chooses a point at least `q` when every reported peak is at
least `q`. -/
private theorem IsStrategyProof.le_of_forall_le_peak {f : Rule V a b} (hf : IsStrategyProof f)
    (hu : IsUnanimous f) (P : V → OrdinalSinglePeaked a b) {q : Set.Icc a b}
    (hq : ∀ i, q ≤ (P i).peak) : q ≤ f P := by
  classical
  refine of_change_reports (C := (q ≤ ·)) f P (fun _ => leftLeaning q)
    (hu _ q fun _ => rfl).ge fun R i hRi hR => ?_
  by_contra hz
  rw [not_le] at hz
  have h₁ := hf (Function.update R i (P i)) i R (eqOn_update R i (P i))
  have h₂ := hf R i (Function.update R i (P i)) (eqOn_update R i (P i)).symm
  rw [Function.update_self] at h₁
  rw [hRi] at h₂
  rcases le_or_gt (f R) (P i).peak with hy | hy
  · exact h₁ ((P i).lt_of_lt_of_le_peak (hz.trans_le hR) hy)
  · exact h₂ (leftLeaning_lt hz.le ((hq i).trans_lt hy))

/-- A strategy-proof unanimous rule chooses a point at most `q` when every reported peak is at
most `q`. -/
private theorem IsStrategyProof.le_of_forall_peak_le {f : Rule V a b} (hf : IsStrategyProof f)
    (hu : IsUnanimous f) (P : V → OrdinalSinglePeaked a b) {q : Set.Icc a b}
    (hq : ∀ i, (P i).peak ≤ q) : f P ≤ q := by
  classical
  refine of_change_reports (C := (· ≤ q)) f P (fun _ => rightLeaning q)
    (hu _ q fun _ => rfl).le fun R i hRi hR => ?_
  by_contra hz
  rw [not_le] at hz
  have h₁ := hf (Function.update R i (P i)) i R (eqOn_update R i (P i))
  have h₂ := hf R i (Function.update R i (P i)) (eqOn_update R i (P i)).symm
  rw [Function.update_self] at h₁
  rw [hRi] at h₂
  rcases le_or_gt (P i).peak (f R) with hy | hy
  · exact h₁ ((P i).lt_of_peak_le_of_lt hy (hR.trans_lt hz))
  · exact h₂ (rightLeaning_lt (hy.trans_le (hq i)) hz.le)

/-- **Strategy-proof single-peaked rules are onto exactly when unanimous.** For a finite
electorate $V$, possibly empty, and a strategy-proof rule $f$ on ordinal single-peaked
preferences on $[a, b]$ (at no profile $P$ does a voter $i$ strictly prefer, under $P_i$, the
outcome at a profile that agrees with $P$ off $i$ to the outcome at $P$), $f$ is onto $[a, b]$
(every point of $[a, b]$ is the outcome at some profile) if and only if it is unanimous
(whenever every voter's peak is $p$, the outcome is $p$).

Source: [J. A. Weymark, *A unified approach to strategy-proofness for single-peaked preferences*
(Lemma 1, §2, p. 533)][weymark2011unified], for a nonempty electorate and alternatives forming
any subset of the real line: a strategy-proof rule chooses an alternative whenever every voter
ranks it first among the outcomes the rule can take, so a strategy-proof rule onto $[a, b]$ is
unanimous. The converse, and the case of an empty electorate, are derived here. -/
theorem IsStrategyProof.surjective_iff_isUnanimous {f : Rule V a b} (hf : IsStrategyProof f) :
    Function.Surjective f ↔ IsUnanimous f :=
  ⟨hf.isUnanimous_of_surjective, fun hu => hu.surjective⟩

/-- **Strategy-proof single-peaked rules are unanimous exactly when Pareto optimal.** For a
finite nonempty electorate $V$ and a strategy-proof rule $f$ on ordinal single-peaked preferences
on $[a, b]$ (at no profile $P$ does a voter $i$ strictly prefer, under $P_i$, the outcome at a
profile that agrees with $P$ off $i$ to the outcome at $P$), $f$ is unanimous (whenever every
voter's peak is $p$, the outcome is $p$) if and only if it is Pareto optimal (at no profile is
there an alternative that every voter weakly prefers to the outcome and some voter strictly
prefers).

Source: [J. A. Weymark, *A unified approach to strategy-proofness for single-peaked preferences*
(§3, p. 535)][weymark2011unified], for the weak notion and alternatives forming any subset of the
real line: a Pareto efficient rule chooses $x$ whenever every voter's peak is $x$. The converse
for strategy-proof rules, and the form for the strong notion through the coincidence of the two
notions, are derived here. -/
theorem IsStrategyProof.isUnanimous_iff_isParetoOptimal [Nonempty V] {f : Rule V a b}
    (hf : IsStrategyProof f) : IsUnanimous f ↔ IsParetoOptimal f := by
  rw [isParetoOptimal_iff_iInf_peak_le_and_le_iSup_peak]
  refine ⟨fun hu P => ⟨?_, ?_⟩, fun h P p hp => ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, ((P j).peak : ℝ) = ⨅ i, ((P i).peak : ℝ) := exists_eq_ciInf_of_finite
    rw [← hj]
    exact Subtype.coe_le_coe.mpr (hf.le_of_forall_le_peak hu P fun i =>
      Subtype.coe_le_coe.mp (hj ▸ ciInf_le (Finite.bddBelow_range fun i => ((P i).peak : ℝ)) i))
  · obtain ⟨k, hk⟩ : ∃ k, ((P k).peak : ℝ) = ⨆ i, ((P i).peak : ℝ) := exists_eq_ciSup_of_finite
    rw [← hk]
    exact Subtype.coe_le_coe.mpr (hf.le_of_forall_peak_le hu P fun i =>
      Subtype.coe_le_coe.mp (hk ▸ le_ciSup (Finite.bddAbove_range fun i => ((P i).peak : ℝ)) i))
  · obtain ⟨hlo, hhi⟩ := h P
    simp only [hp, ciInf_const, ciSup_const] at hlo hhi
    exact Subtype.ext (le_antisymm hhi hlo)

/-- **Strategy-proofness equates ontoness, unanimity and Pareto optimality.** Let $V$ be a finite
electorate and $f$ a rule on ordinal single-peaked preferences on $[a, b]$.

* If $f$ is strategy-proof (at no profile $P$ does a voter $i$ strictly prefer, under $P_i$, the
  outcome at a profile that agrees with $P$ off $i$ to the outcome at $P$), then $f$ is onto
  $[a, b]$ (every point of $[a, b]$ is the outcome at some profile) if and only if it is unanimous
  (whenever every voter's peak is $p$, the outcome is $p$), also when $V$ is empty; and if
  moreover $V$ is nonempty, then $f$ is unanimous if and only if it is Pareto optimal (at no
  profile is there an alternative that every voter weakly prefers to the outcome and some voter
  strictly prefers).
* If $V$ is nonempty, then, whether or not $f$ is strategy-proof, $f$ is weakly Pareto optimal (at
  no profile is there an alternative that every voter strictly prefers to the outcome) if and only
  if it is Pareto optimal, and $f$ is Pareto optimal if and only if at every profile $P$ the
  outcome lies between the smallest and the largest reported peak:
  $\min_{i \in V} p_i \le f(P) \le \max_{i \in V} p_i$, where $p_i$ is the peak of $P_i$.

Source: [J. A. Weymark, *A unified approach to strategy-proofness for single-peaked preferences*
(Lemma 1 and footnote 5, §2, p. 533; §3, p. 535; §4, p. 536; proof of Theorem 3, §5,
p. 544)][weymark2011unified], for alternatives forming any subset of the real line and a nonempty
electorate, as cited in the theorems above; the parts those theorems mark as derived here,
including the empty electorate, are derived here. -/
theorem surjective_iff_isUnanimous_iff_isParetoOptimal (f : Rule V a b) :
    (IsStrategyProof f → (Function.Surjective f ↔ IsUnanimous f) ∧
      (Nonempty V → (IsUnanimous f ↔ IsParetoOptimal f))) ∧
    (Nonempty V → (IsWeaklyParetoOptimal f ↔ IsParetoOptimal f) ∧
      (IsParetoOptimal f ↔ ∀ P : V → OrdinalSinglePeaked a b,
        (⨅ i, ((P i).peak : ℝ)) ≤ f P ∧ (f P : ℝ) ≤ ⨆ i, ((P i).peak : ℝ))) :=
  ⟨fun hf => ⟨hf.surjective_iff_isUnanimous, fun _ => hf.isUnanimous_iff_isParetoOptimal⟩,
    fun _ => ⟨isWeaklyParetoOptimal_iff_isParetoOptimal f,
      isParetoOptimal_iff_iInf_peak_le_and_le_iSup_peak f⟩⟩

end Rule

end MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked
