/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StablePathsDisputeWheels
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Commercial routing without dispute wheels

Read a path from its source toward the destination. A hop from a provider to its customer is
*downhill*, the reverse hop is *uphill*, and a link in neither direction is a peer link.
A valley-free path can climb, cross at most one peer link, and descend. A policy need not
permit every such path or rank paths by length.

## References

* [L. Gao and J. Rexford, *Stable Internet Routing Without Global Coordination*
  (§V.A.1, Guideline A and Theorem 5.1)][gaoRexford2001stable].
* [J. Feigenbaum, M. Schapira and S. Shenker, *Distributed Algorithmic Mechanism Design*
  (§14.3.3.1)][feigenbaumSchapiraShenker2007distributed]. The chapter additionally ranks peer
  routes above provider routes; the proof here needs no such comparison.
-/

public section

namespace MathlibExt.GameTheory.StablePaths

open SimpleGraph Relation

variable {V : Type*} {G : SimpleGraph V}

/-- **Gao–Rexford conditions.** In a finite stable paths problem, $C(u,v)$ means that $v$ is
a customer of $u$. Such pairs are links, and no positive chain of them returns to its start.
Thus each link has at most one customer direction; links with neither direction are peer links.
On every permitted path, of any two hops in their path order, the earlier goes uphill or the
later goes downhill. At a given vertex, every permitted path starting downhill has strictly
higher rank than every permitted path starting through a peer or provider.

Source: [L. Gao and J. Rexford, *Stable Internet Routing Without Global Coordination*
(§V.A.1, Guideline A)][gaoRexford2001stable]. -/
structure GaoRexford [Finite V] {d : V} (I : Instance G d) (C : V → V → Prop) : Prop where
  /-- **Customer links.** If $C(u,v)$, then $u$ and $v$ are adjacent. -/
  adjacent : ∀ {u v}, C u v → G.Adj u v
  /-- **Acyclic hierarchy.** No nonempty directed chain of customer links closes. -/
  acyclic : ∀ u, ¬ TransGen C u u
  /-- **Valley-free permission.** After any hop that is not uphill, all later hops are downhill. -/
  valleyFree : ∀ {u} (p : {p // p ∈ I.permitted u}),
    p.val.darts.Pairwise fun a b ↦ C a.snd a.fst ∨ C b.fst b.snd
  /-- **Customer preference.** A downhill first hop strictly outranks any noncustomer first hop. -/
  customerPref : ∀ {u} (p q : {p // p ∈ I.permitted u}),
    C u p.val.snd → ¬ C u q.val.snd → I.rank q < I.rank p

-- A nonempty walk whose hops all follow a relation is a positive chain in it.
private theorem chain_of_darts {u v : V} {R : V → V → Prop} (p : G.Walk u v)
    (hn : ¬ p.Nil) (along : ∀ e ∈ p.darts, R e.fst e.snd) : TransGen R u v := by
  induction p with
  | nil => exact (hn .nil).elim
  | @cons u w v h p ih =>
    have huw : R u w := along _ (.head _)
    by_cases hp : p.Nil
    · cases hp
      exact .single huw
    · exact (ih hp fun e he ↦ along e (.tail _ he)).head huw

-- Follow successive positive chains for one full lap, carrying the invariant P.
open scoped Fin.NatCast in
private theorem cycle_of_step {k : ℕ} [NeZero k] {x : Fin k → V} {P : Fin k → Prop}
    {R : V → V → Prop} (i : Fin k) (hi : P i)
    (step : ∀ j, P j → TransGen R (x j) (x (j + 1)) ∧ P (j + 1)) : TransGen R (x i) (x i) := by
  have lap (n : ℕ) : TransGen R (x i) (x (i + Nat.cast (n + 1))) ∧ P (i + Nat.cast (n + 1)) := by
    induction n with
    | zero => simpa using step i hi
    | succ n ih =>
      obtain ⟨hnext, hP⟩ := step _ ih.2
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using And.intro (ih.1.trans hnext) hP
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  have hwrap : m + 1 = k := hm.symm
  simpa only [hwrap, Fin.natCast_self, add_zero] using (lap m).1

variable {C : V → V → Prop}

-- Once the first hop is downhill, every hop is downhill, including the first itself.
private theorem all_down {u v : V} (p : G.Walk u v) (hfirst : C u p.snd)
    (acyclic : ∀ z, ¬ TransGen C z z)
    (hfree : p.darts.Pairwise fun a b ↦ C a.snd a.fst ∨ C b.fst b.snd) :
    ∀ e ∈ p.darts, C e.fst e.snd := by
  cases p with
  | nil => simp
  | @cons u w v h p =>
    have huw : C u w := by simpa only [Walk.snd_cons] using hfirst
    intro e he
    obtain rfl | ht := List.mem_cons.mp he
    · exact huw
    · exact ((List.pairwise_cons.mp hfree).1 e ht).resolve_left fun hwu ↦
        acyclic u ((TransGen.single huw).tail hwu)

variable [Finite V] {d : V} {I : Instance G d} {k : ℕ} [NeZero k]

private theorem downhill_step (H : GaoRexford I C) (W : DisputeWheel I k) (i : Fin k)
    (hi : C (W.pivot i) (W.spoke i).val.snd) :
    TransGen C (W.pivot i) (W.pivot (i + 1)) ∧ C (W.pivot (i + 1)) (W.spoke (i + 1)).val.snd := by
  let splice := (W.rim i).append (W.spoke (i + 1)).val
  have first : C (W.pivot i) splice.snd := by
    by_contra hnot
    exact (W.rank_le i).not_gt (H.customerPref (W.spoke i) ⟨splice, W.splice_mem i⟩ hi hnot)
  have hall := all_down splice first H.acyclic (H.valleyFree ⟨splice, W.splice_mem i⟩)
  simp only [splice, Walk.darts_append, List.mem_append, or_imp, forall_and] at hall
  refine ⟨chain_of_darts _ (Walk.not_nil_of_ne (W.pivot_ne_next i)) hall.1, ?_⟩
  exact hall.2 _ (Walk.firstDart_mem_darts (Walk.not_nil_iff_lt_length.mpr (W.spoke_pos _)))

private theorem uphill_rim (H : GaoRexford I C) (W : DisputeWheel I k) (i : Fin k)
    (hn : ¬ C (W.pivot (i + 1)) (W.spoke (i + 1)).val.snd) :
    TransGen (Function.swap C) (W.pivot i) (W.pivot (i + 1)) := by
  have hfree := H.valleyFree ⟨_, W.splice_mem i⟩
  rw [Walk.darts_append, List.pairwise_append] at hfree
  apply chain_of_darts (W.rim i) (Walk.not_nil_of_ne (W.pivot_ne_next i))
  intro e he
  have hfirst := Walk.firstDart_mem_darts (Walk.not_nil_iff_lt_length.mpr (W.spoke_pos (i + 1)))
  exact (hfree.2.2 e he _ hfirst).resolve_right hn

/-- **Commercial routing has no dispute wheel.** Under the Gao–Rexford conditions, no wheel of
positive size $k$ exists, even if a pivot may tie its own spoke with the rim followed by the
next spoke. A customer spoke forces a downhill rim and another customer spoke. If there is no
customer spoke, all rims instead run uphill. Either direction closes a customer chain.

Source: [J. Feigenbaum, M. Schapira and S. Shenker, *Distributed Algorithmic Mechanism Design*
(§14.3.3.1)][feigenbaumSchapiraShenker2007distributed]. The weak-preference wheel is ruled out
here without ordering peer routes relative to provider routes. -/
theorem GaoRexford.noDisputeWheel (H : GaoRexford I C) (k : ℕ) [NeZero k] :
    IsEmpty (DisputeWheel I k) := by
  constructor
  intro W
  let customer (i : Fin k) := C (W.pivot i) (W.spoke i).val.snd
  by_cases hex : ∃ i, customer i
  · obtain ⟨i, hi⟩ := hex
    have step (j : Fin k) (hj : customer j) :
        TransGen C (W.pivot j) (W.pivot (j + 1)) ∧ customer (j + 1) := downhill_step H W j hj
    have descent := cycle_of_step (P := customer) i hi step
    exact H.acyclic _ descent
  · have noncustomer (i : Fin k) : ¬ customer i := fun hi ↦ hex ⟨i, hi⟩
    have uphill (i : Fin k) : TransGen (Function.swap C) (W.pivot i) (W.pivot (i + 1)) :=
      uphill_rim H W i (noncustomer (i + 1))
    have lap : TransGen (Function.swap C) (W.pivot 0) (W.pivot 0) :=
      cycle_of_step (P := fun _ ↦ True) 0 trivial fun j _ ↦ ⟨uphill j, trivial⟩
    exact H.acyclic _ (transGen_swap.mp lap)

/-- **Gao–Rexford conditions guarantee BGP stability.** Consider a finite stable paths problem
with an acyclic provider-to-customer relation, valley-free permitted paths and strict preference
for customer routes over peer and provider routes. There is no dispute wheel. There is exactly
one stable assignment $\pi$; from any initial assignment, every best-response run with each
vertex activated arbitrarily late agrees with $\pi$ at all sufficiently late times.

Source: [L. Gao and J. Rexford, *Stable Internet Routing Without Global Coordination*
(§V.A.1, Theorem 5.1)][gaoRexford2001stable]; [J. Feigenbaum, M. Schapira and S. Shenker,
*Distributed Algorithmic Mechanism Design* (§14.3.3.1)][feigenbaumSchapiraShenker2007distributed].
The convergence assertion here concerns best responses to current assignments. -/
theorem GaoRexford.stability (H : GaoRexford I C) :
    (∀ (n : ℕ) [NeZero n], IsEmpty (DisputeWheel I n)) ∧
      ∃ π, I.IsStable π ∧ (∀ π', I.IsStable π' → π' = π) ∧
        ∀ (σ : ℕ → Set V) (run : ℕ → (u : V) → Option {p // p ∈ I.permitted u}), I.IsRun σ run →
          (∀ u T, ∃ t, T ≤ t ∧ u ∈ σ t) → ∃ T, ∀ t, T ≤ t → run t = π :=
  ⟨H.noDisputeWheel, (existsUnique_isStable_of_noDisputeWheel I).1 H.noDisputeWheel⟩

end MathlibExt.GameTheory.StablePaths
