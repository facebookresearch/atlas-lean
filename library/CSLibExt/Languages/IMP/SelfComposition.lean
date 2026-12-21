/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Languages.SafetyLiveness
public import CSLibExt.Languages.IMP.Hoare
public import CSLibExt.Languages.IMP.TwoRunProduct
public import CSLibExt.Logics.Hyperproperties
import Mathlib.Data.Fintype.EquivFin

/-!
# Self-composition reduces 2-safety to safety

Two forms of self-composition turn a property of pairs of executions into a property of single
executions. The `k`-product `kProduct k S` of a system `S` runs `k` copies of `S` side by side,
and every `k`-safety hyperproperty of `S` becomes a safety property of `kProduct k S`. For an
IMP command `c`, a relation between the final states of two terminating runs from related
initial states becomes a partial-correctness Hoare triple for its two-run product
`c.twoRunProduct`.

## Main definitions

* `Cslib.Temporal.kProduct`: the `k`-product of a system.

## Main results

* `Cslib.IMP.selfComposition_reduces_twoSafety`: both reductions, which
  `Cslib.Temporal.exists_isSafety_iff_kProduct_le` and
  `Cslib.IMP.forall_bigStep_iff_valid_twoRunProduct` also give one at a time.

## Implementation notes

* A trace over `Fin k → State` lies in `kProduct k S` when each of its `k` components does.
* The safety property of the first part consists of the traces whose components realize no bad
  thing of the hyperproperty, that is, no observation of at most `k` finite traces that excludes
  every trace set realizing it. All components of a trace have the same positions, so no
  padding state is needed to read finite traces of different lengths off them.
* The first part chooses the safety property before the system. Chosen after a nonempty system,
  the set of all traces or the empty set would do for every hyperproperty.
* The first part assumes the system nonempty, as systems are in the source. For `k ≥ 1` the
  empty system has an empty `k`-product, which lies in every trace property, while the empty
  hyperproperty is `k`-safety and does not contain the empty system.
* The second part reads the pre- and postcondition on pairs of states through `pairStates`;
  every state is such a pair (`pairStatesEquiv`).

## References

* [M. R. Clarkson and F. B. Schneider, *Hyperproperties* (§4, Theorem 2, p. 1171; Appendix D,
  pp. 1197–1198)][clarkson2010hyperproperties]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Temporal

open ωSequence

variable {State : Type*}

/-- **$k$-product of a system.** Let $S$ be a set of infinite traces over a type of states
$\Sigma$, and let $k \in \mathbb{N}$. The $k$-product $S^k$ is the set of infinite traces over
$\Sigma^k$, the maps $\{0, \dots, k - 1\} \to \Sigma$, whose $k$ components, read position by
position, are traces of $S$. For $k = 0$, $\Sigma^0$ has one element, and $S^0$ consists of the
one trace over it, whatever $S$ is.

Source claims: Clarkson and Schneider remark that taking the 2-product $S^2$ of a system amounts
to its self-composition $S \times S$ (§4, p. 1170).

Source: [M. R. Clarkson and F. B. Schneider, *Hyperproperties*
(§4, p. 1170)][clarkson2010hyperproperties]. -/
def kProduct (k : ℕ) (S : ωLanguage State) : ωLanguage (Fin k → State) :=
  ⟨{t | ∀ i, t.map (fun x => x i) ∈ S}⟩

-- The traces over `Fin k → State` whose components realize no observation of at most `k` finite
-- traces that excludes from `K` every trace set realizing it.
private def kSafetyProduct (k : ℕ) (K : Set (ωLanguage State)) : ωLanguage (Fin k → State) :=
  ⟨{t | ∀ M : Finset (List State), M.card ≤ k →
    (∀ T : ωLanguage State, (∀ u ∈ M, ∃ s ∈ T, s.take u.length = u) → T ∉ K) →
      ¬ ∀ u ∈ M, ∃ i, (t.map (fun x => x i)).take u.length = u}⟩

-- A component's prefix of length at most `n` depends only on the first `n` positions.
private theorem take_map_eq_of_take_eq {k : ℕ} {t t' : ωSequence (Fin k → State)} {n m : ℕ}
    (h : t'.take n = t.take n) (hm : m ≤ n) (i : Fin k) :
    (t'.map (fun x => x i)).take m = (t.map (fun x => x i)).take m := by
  rw [← map_take, ← map_take]
  congr 1
  have h' := congrArg (List.take m) h
  rwa [take_take, take_take, Nat.min_eq_right hm] at h'

private theorem isSafety_kSafetyProduct (k : ℕ) (K : Set (ωLanguage State)) :
    (kSafetyProduct k K).IsSafety := by
  rw [ωLanguage.isSafety_iff]
  intro t ht
  change ¬ ∀ M : Finset (List State), M.card ≤ k →
    (∀ T : ωLanguage State, (∀ u ∈ M, ∃ s ∈ T, s.take u.length = u) → T ∉ K) →
      ¬ ∀ u ∈ M, ∃ i, (t.map (fun x => x i)).take u.length = u at ht
  push Not at ht
  obtain ⟨M, hcard, hbad, hreal⟩ := ht
  refine ⟨M.sup List.length, fun ys hys => hys M hcard hbad fun u hu => ?_⟩
  obtain ⟨i, hi⟩ := hreal u hu
  have hle : (t.take (M.sup List.length)).length ≥ M.sup List.length :=
    (length_take _ _).ge
  have hpre : (t.take (M.sup List.length) ++ω ys).take (M.sup List.length) =
      t.take (M.sup List.length) := by
    rw [take_append_of_le_length (h := hle), List.take_of_length_le (length_take _ _).le]
  exact ⟨i, (take_map_eq_of_take_eq hpre (Finset.le_sup (f := List.length) hu) i).trans hi⟩

-- The first reduction: Clarkson and Schneider's Theorem 2, with one safety property for all
-- nonempty systems.
theorem exists_isSafety_iff_kProduct_le (k : ℕ) {K : Set (ωLanguage State)}
    (hK : IsKSafety k K) :
    ∃ Khat : ωLanguage (Fin k → State), Khat.IsSafety ∧
      ∀ S : ωLanguage State, (∃ t, t ∈ S) → (S ∈ K ↔ kProduct k S ≤ Khat) := by
  refine ⟨kSafetyProduct k K, isSafety_kSafetyProduct k K,
    fun S hS => ⟨fun hSK t ht => ?_, fun hle => ?_⟩⟩
  · intro M _ hbad hreal
    refine hbad S (fun u hu => ?_) hSK
    obtain ⟨i, hi⟩ := hreal u hu
    exact ⟨_, ht i, hi⟩
  · by_contra hSK
    obtain ⟨M, hcard, hreal, hbad⟩ := isKSafety_iff.mp hK S hSK
    choose w hwS hwu using hreal
    obtain ⟨s₀, hs₀⟩ := hS
    let comp : Fin k → ωSequence State := fun i =>
      if h : i.val < M.card then
        w (M.equivFin.symm ⟨i.val, h⟩) (M.equivFin.symm ⟨i.val, h⟩).2
      else s₀
    let t : ωSequence (Fin k → State) := ⟨fun n i => comp i n⟩
    have hcomp (i : Fin k) : t.map (fun x => x i) = comp i := rfl
    have ht : t ∈ kProduct k S := by
      intro i
      rw [hcomp]
      by_cases h : i.val < M.card
      · simp only [comp, h, dite_true]
        exact hwS _ _
      · simp only [comp, h, dite_false]
        exact hs₀
    refine hle ht M hcard hbad fun u hu => ?_
    refine ⟨⟨M.equivFin ⟨u, hu⟩, lt_of_lt_of_le (M.equivFin ⟨u, hu⟩).isLt hcard⟩, ?_⟩
    rw [hcomp]
    simp only [comp, (M.equivFin ⟨u, hu⟩).isLt, dite_true, Fin.eta, Equiv.symm_apply_apply]
    exact hwu u hu

end Cslib.Temporal

namespace Cslib.IMP

-- The second reduction, for terminating runs of IMP commands.
theorem forall_bigStep_iff_valid_twoRunProduct (c : Cmd)
    (pre post : State → State → Prop) :
    (∀ s₀ s₁ t₀ t₁, pre s₀ s₁ → BigStep c s₀ t₀ → BigStep c s₁ t₁ → post t₀ t₁) ↔
      Valid (fun u => ∃ s₀ s₁, pre s₀ s₁ ∧ pairStates s₀ s₁ = u) c.twoRunProduct
        (fun v => ∃ t₀ t₁, post t₀ t₁ ∧ pairStates t₀ t₁ = v) := by
  constructor
  · rintro h u v ⟨s₀, s₁, hpre, rfl⟩ hrun
    obtain ⟨⟨t₀, t₁⟩, rfl⟩ := pairStatesEquiv.surjective v
    obtain ⟨h₀, h₁⟩ := (bigStep_twoRunProduct_iff c s₀ s₁ t₀ t₁).mpr hrun
    exact ⟨t₀, t₁, h s₀ s₁ t₀ t₁ hpre h₀ h₁, rfl⟩
  · intro h s₀ s₁ t₀ t₁ hpre h₀ h₁
    obtain ⟨t₀', t₁', hpost, he⟩ :=
      h ⟨s₀, s₁, hpre, rfl⟩ ((bigStep_twoRunProduct_iff c s₀ s₁ t₀ t₁).mp ⟨h₀, h₁⟩)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pairStatesEquiv.injective (a₁ := (t₀', t₁'))
      (a₂ := (t₀, t₁)) he)
    exact hpost

/-- **Self-composition reduces 2-safety to safety.**

1. Let $\Sigma$ be a type of states and $k \in \mathbb{N}$. For a set $S$ of infinite traces over
   $\Sigma$, let $S^k$ be its $k$-product, the set of infinite traces over $\Sigma^k$, the maps
   $\{0, \dots, k - 1\} \to \Sigma$, whose $k$ components, read position by position, are traces
   of $S$. Let $K$ be a $k$-safety hyperproperty over $\Sigma$: for every set $T$ of infinite
   traces with $T \notin K$ there is a finite set $M$ of at most $k$ finite traces, each a prefix
   of some trace in $T$, such that no set $T'$ of infinite traces in which each element of $M$ is
   a prefix of some trace lies in $K$. Then there is a safety property $\hat K$ over $\Sigma^k$,
   depending only on $K$, such that for every system $S$ over $\Sigma$, a nonempty set of
   infinite traces, $S \in K$ if and only if $S^k \subseteq \hat K$. Here a safety property is a
   set of infinite traces that is closed in the product of discrete topologies, so that every
   trace outside it has a finite prefix none of whose infinite extensions lies in it. The case
   $k = 0$ is included: then $S^0$ consists of the one trace over the one-element set
   $\Sigma^0$.
2. Let $c$ be a command of IMP, whose variables are $x_i$ for $i \in \mathbb{N}$ and whose states
   are maps $s : \mathbb{N} \to \mathbb{N}$, with big-step semantics
   $\langle c, s \rangle \Downarrow t$. Let $c^{(0)}$ and $c^{(1)}$ be the copies of $c$ in which
   every variable $x_i$ is renamed to $x_{2i}$ and to $x_{2i+1}$, and pair states by
   $\langle s_0, s_1 \rangle(2i) = s_0(i)$ and $\langle s_0, s_1 \rangle(2i + 1) = s_1(i)$. For
   relations $\mathit{Pre}$ and $\mathit{Post}$ on pairs of states, the following are
   equivalent:
   - for all states $s_0, s_1, t_0, t_1$ with $\mathit{Pre}(s_0, s_1)$,
     $\langle c, s_0 \rangle \Downarrow t_0$ and $\langle c, s_1 \rangle \Downarrow t_1$, we have
     $\mathit{Post}(t_0, t_1)$;
   - the partial-correctness Hoare triple with precondition
     $\{\langle s_0, s_1 \rangle \mid \mathit{Pre}(s_0, s_1)\}$, command $c^{(0)} ; c^{(1)}$ and
     postcondition $\{\langle t_0, t_1 \rangle \mid \mathit{Post}(t_0, t_1)\}$ is valid: every
     terminating run of $c^{(0)} ; c^{(1)}$ from a state $\langle s_0, s_1 \rangle$ with
     $\mathit{Pre}(s_0, s_1)$ ends in a state $\langle t_0, t_1 \rangle$ with
     $\mathit{Post}(t_0, t_1)$.

Part 2 concerns pairs of terminating runs only.

Source: [M. R. Clarkson and F. B. Schneider, *Hyperproperties* (§4, pp. 1169–1171;
Theorem 2, p. 1171; Appendix D, pp. 1197–1198)][clarkson2010hyperproperties], whose systems are
nonempty sets of infinite traces (§2, p. 1160). The displayed formula of Theorem 2
chooses $\hat K$ after $S$; part 1 is the form in which $\hat K$ depends only on $K$, which the
text before the theorem announces and the proof in Appendix D constructs. Part 2 is derived here
for IMP from the sequential self-composition of §4. -/
theorem selfComposition_reduces_twoSafety :
    (∀ {α : Type*} (k : ℕ) (K : Set (ωLanguage α)), Temporal.IsKSafety k K →
      ∃ Khat : ωLanguage (Fin k → α), Khat.IsSafety ∧
        ∀ S : ωLanguage α, (∃ t, t ∈ S) → (S ∈ K ↔ Temporal.kProduct k S ≤ Khat)) ∧
    ∀ (c : Cmd) (pre post : State → State → Prop),
      (∀ s₀ s₁ t₀ t₁, pre s₀ s₁ → BigStep c s₀ t₀ → BigStep c s₁ t₁ → post t₀ t₁) ↔
        Valid (fun u => ∃ s₀ s₁, pre s₀ s₁ ∧ pairStates s₀ s₁ = u) c.twoRunProduct
          (fun v => ∃ t₀ t₁, post t₀ t₁ ∧ pairStates t₀ t₁ = v) :=
  ⟨fun k _ hK => Temporal.exists_isSafety_iff_kProduct_le k hK,
    forall_bigStep_iff_valid_twoRunProduct⟩

end Cslib.IMP
