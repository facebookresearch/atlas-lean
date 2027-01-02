/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.FewestSettlementTransfers.Payments
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Tauto

/-!
# The fewest transfers that settle integer balances

A transaction costs one, regardless of its amount or endpoints. The allowed graph is complete:
no tree or transport metric is part of the input. A settling script on *all* accounts, including
zero intermediaries, induces zero-sum components on the nonzero support. Each transaction can join
at most two groups. The resulting lower bound meets the explicit script obtained from a largest
zero-sum partition.
-/

public section

namespace Cslib.Algorithms.Lean.FewestSettlementTransfers

open Finset

variable {V : Type*} [DecidableEq V]

/-- **Accounts with a nonzero outstanding balance.** Only these accounts need positions
in the subset table. Zero-balance intermediaries are nevertheless allowed in the scripts
against which the constructed count is compared.

Source: Pătcaş, [§3.3, p. 197](https://arxiv.org/pdf/1111.3663v1#page=6), for partitioning
the nonzero support. -/
@[expose] def active [Fintype V] (b : V → ℤ) : Finset V := univ.filter fun x => b x ≠ 0

/-- **Balance conservation inside any closed group.** If every payment has both or
neither endpoint in a group, execution preserves that group's total. No restriction on
temporary balances, zero amounts, repeated payments, or self-payments is needed.

Source: Pătcaş, [§1, Definition 5, p. 194](https://arxiv.org/pdf/1111.3663v1#page=3), for the account
net-balance characterization. The sequential group invariant is proved here. -/
theorem sum_run (b : V → ℤ) (p : List (Payment V)) (S : Finset V)
    (closed : ∀ t ∈ p, t.payer ∈ S ↔ t.payee ∈ S) : ∑ x ∈ S, run b p x = ∑ x ∈ S, b x := by
  induction p generalizing b with
  | nil => rfl
  | cons t l ih =>
    exact (ih (t.post b) fun q h => closed q (List.mem_cons_of_mem _ h)).trans
      (t.sum_post b S (closed _ List.mem_cons_self))

private def mergeLabel (a d x : V) := if x = a then d else x

-- Equal labels propagate through subsequent unions. Isolated accounts keep distinct labels.
private def labels : List (Payment V) → V → V
  | [] => id
  | t :: l => let f := labels l; fun x => mergeLabel (f t.payer) (f t.payee) (f x)

private theorem endpoints (p : List (Payment V)) (t : Payment V) (h : t ∈ p) :
    labels p t.payer = labels p t.payee := by
  induction p with
  | nil => simp at h
  | cons s l ih =>
    rcases List.mem_cons.mp h with rfl | m
    · simp [labels,mergeLabel]
    · exact congrArg (mergeLabel ((labels l) s.payer) ((labels l) s.payee)) (ih m)

private theorem enough_labels (p : List (Payment V)) (S : Finset V) :
    S.card ≤ p.length + (S.image (labels p)).card := by
  induction p with
  | nil => simp [labels]
  | cons t l ih =>
    let f := labels l; let U := S.image f
    have keep : U.erase (f t.payer) ⊆ S.image (labels (t::l)) := by
      intro z mem; obtain ⟨ne,old⟩ := mem_erase.mp mem; obtain ⟨x,hx,rfl⟩ := mem_image.mp old
      exact mem_image.mpr ⟨x,hx,show (if f x = f t.payer then f t.payee else f x) = f x
        from ite_eq_right ne⟩
    have lose : U.card ≤ (U.erase (f t.payer)).card + 1 := by
      by_cases mem : f t.payer ∈ U
      · exact (card_erase_add_one mem).symm.le
      · simp [erase_eq_of_notMem mem]
    have := card_le_card keep; change S.card ≤ l.length + U.card at ih
    simp only [List.length_cons]; omega

private theorem blocks_of_labels (b : V → ℤ) (f : V → V) (S : Finset V)
    (zero : ∀ a, ∑ x ∈ S.filter (fun x => f x = a), b x = 0) :
    ∃ p, Balanced b S p ∧ p.length = (S.image f).card := by
  induction S using (measure Finset.card).wf.induction with
  | h S ih =>
    rcases S.eq_empty_or_nonempty with e | ⟨v,hv⟩
    · subst S; exact ⟨[],rfl,by simp⟩
    let A := S.filter (fun x => f x = f v); let R := S \ A
    have ne : A.Nonempty := ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
    have sub : A ⊆ S := filter_subset ..
    have less : R.card < S.card := by
      have := card_pos.mpr ne; have := card_le_card sub
      dsimp [R]; rw [card_sdiff_of_subset sub]; omega
    have fibers (a) : R.filter (fun x => f x = a) =
        (if a = f v then ∅ else S.filter (fun x => f x = a)) := by
      ext x; by_cases e : a = f v <;> simp [R,A,e] <;> aesop
    have rest (a) : ∑ x ∈ R.filter (fun x => f x = a), b x = 0 := by
      rw [fibers]; split <;> simp [zero]
    obtain ⟨ps,valid,cnt⟩ := ih R less rest
    have erased : R.image f = (S.image f).erase (f v) := by
      ext a; simp only [R,A,mem_image,mem_sdiff,mem_filter,mem_erase]; aesop
    have vm : f v ∈ S.image f := mem_image_of_mem _ hv
    exact ⟨A::ps,⟨ne,sub,zero _,valid⟩,by rw [List.length_cons,cnt,erased,card_erase_add_one vm]⟩

/-- **Any settling script yields a zero-sum partition.** With $m$ transfers and $s$
initially nonzero accounts, their support partitions into at least $s-m$ nonempty
zero-sum parts. A script may route payments through initially balanced intermediaries;
its endpoints need not obey debt or credit limits for this lower bound.

Source: Pătcaş, [§3.3, p. 197](https://arxiv.org/pdf/1111.3663v1#page=6), for the
partition characterization. The lower bound for arbitrary sequential scripts is proved here. -/
theorem partition_of_script [Fintype V] (b : V → ℤ) (p : List (Payment V))
    (doneBy : ∀ x, run b p x = 0) :
    ∃ parts, Balanced b (active b) parts ∧ (active b).card ≤ p.length + parts.length := by
  let f := labels p
  have balanced (a) : ∑ x ∈ (active b).filter (fun x => f x = a), b x = 0 := by
    let C := univ.filter (fun x => f x = a)
    have closed (t) (ht : t ∈ p) : t.payer ∈ C ↔ t.payee ∈ C := by
      have e : f t.payer = f t.payee := endpoints p t ht; simp [C,e]
    have whole := (sum_run b p C closed).symm; simp only [doneBy,sum_const_zero] at whole
    rw [← whole]; apply sum_subset
    · intro x hx; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · intro x hx miss; contrapose! miss
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,miss⟩,(mem_filter.mp hx).2⟩
  obtain ⟨parts,valid,count⟩ := blocks_of_labels b f (active b) balanced
  exact ⟨parts,valid,count ▸ enough_labels p (active b)⟩

/-- **Fewest-transfer settlement.** Reject a nonzero total. Otherwise partition the
nonzero accounts into a maximum number of nonempty zero-total blocks. Return this partition
together with a list of positive payments discharging those blocks. All-zero input has
empty support, needs no payment and does not require a distinguished account.

Source: Pătcaş, [§3.3, pp. 197–198](https://arxiv.org/pdf/1111.3663v1#page=6), for subset
optimization of the number of transfers. The returned partition and script are witnesses. -/
def settle [Fintype V] [LinearOrder V] (b : V → ℤ) :
    Option (List (Finset V) × List (Payment V)) :=
  if ∑ v, b v = 0 then
    let parts := maxBlocks b (active b)
    some (parts,discharge b parts)
  else none

/-- **Every maximum partition of the nonzero support gives a shortest script.** For
integer balances on finitely many labelled accounts, let $s$ be the support size and let
$q$ be the largest number of nonempty zero-sum blocks partitioning that support. Discharging
any such maximum partition clears the balances with exactly $s-q$ legal payments. Even a
competitor allowed to overpay or use any pair of accounts cannot use fewer.

Source: Pătcaş, [§3.3, p. 197](https://arxiv.org/pdf/1111.3663v1#page=6), for the equivalence
between maximum partitions and minimum transfer counts. -/
theorem discharge_of_maximum [Fintype V] [LinearOrder V] (b : V → ℤ) (parts : List (Finset V))
    (hp : Balanced b (active b) parts)
    (best : ∀ q, Balanced b (active b) q → q.length ≤ parts.length) :
    let p := discharge b parts
    Legal b p ∧ (∀ x, run b p x = 0) ∧ p.length = (active b).card - parts.length ∧
      ∀ q : List (Payment V), (∀ x, run b q x = 0) → p.length ≤ q.length := by
  obtain ⟨legal,inside,outside,up⟩ := discharge_spec b (active b) parts hp
  have doneBy (x) : run b (discharge b parts) x = 0 := by
    by_cases m : x ∈ active b
    · exact inside x m
    · exact (outside x m).trans (by simpa [active] using m)
  have lower (q : List (Payment V)) (h : ∀ x, run b q x = 0) :
      (active b).card ≤ q.length + parts.length := by
    obtain ⟨p,z,le⟩ := partition_of_script b q h
    exact le.trans (Nat.add_le_add_left (best _ z) _)
  have := lower _ doneBy
  refine ⟨legal,doneBy,by omega,?_⟩; intro q h; have := lower _ h; omega

/-- **Minimum number of settlement transfers.** On finitely many labelled accounts with
integer balances, any payer may pay any payee and each payment counts once regardless of
amount. If the total balance is zero, the returned script clears all balances without
overpaying. Its length is the size of the nonzero support minus the maximum number of
nonempty zero-sum blocks partitioning that support. This is least among all settling
scripts, even those using zero-balance intermediaries or temporarily changing signs.
A nonzero total makes settlement impossible.

Source: Pătcaş, [§3.3, p. 197](https://arxiv.org/pdf/1111.3663v1#page=6), for the exact count.
The executable certificates and comparison against sequential scripts are proved here. -/
theorem settle_spec [Fintype V] [LinearOrder V] (b : V → ℤ) :
    match settle b with
    | none => (∑ v, b v) ≠ 0 ∧ ¬ ∃ p : List (Payment V), ∀ x, run b p x = 0
    | some (parts,p) => Balanced b (active b) parts ∧
        (∀ q, Balanced b (active b) q → q.length ≤ parts.length) ∧ Legal b p ∧
        (∀ x, run b p x = 0) ∧ p.length = (active b).card - parts.length ∧
        IsLeast {k | ∃ q : List (Payment V), (∀ x, run b q x = 0) ∧ q.length = k} p.length := by
  by_cases total : ∑ v, b v = 0
  · rw [settle,ite_eq_left total]
    let D := active b; let P := maxBlocks b D; let p := discharge b P
    have sum : ∑ v ∈ D, b v = 0 := by
      rw [← total]; apply sum_subset (subset_univ _); intro x _ out; simpa [D,active] using out
    obtain ⟨valid,best⟩ := maxBlocks_spec b D sum
    obtain ⟨legal,finish,len,least⟩ := discharge_of_maximum b P valid best
    refine ⟨valid,best,legal,finish,len,⟨p,finish,rfl⟩,?_⟩
    rintro _ ⟨q,doneBy,rfl⟩; exact least q doneBy
  · rw [settle,ite_eq_right total]
    refine ⟨total,?_⟩; rintro ⟨p,ok⟩
    have h := sum_run b p univ (by simp); exact total (h.symm.trans (by simp [ok]))

/-- **Zero total balance characterizes feasibility.** There is a sequentially legal
script ending at zero if and only if the input balances sum to zero. This includes the
empty account type and the all-zero vector.

Source: Pătcaş, [§1, Definition 5, p. 194](https://arxiv.org/pdf/1111.3663v1#page=3), for the net-balance
criterion. Sequential no-overpayment feasibility is proved here. -/
theorem can_settle_iff [Fintype V] [LinearOrder V] (b : V → ℤ) :
    (∃ p : List (Payment V), Legal b p ∧ ∀ x, run b p x = 0) ↔ ∑ x, b x = 0 := by
  constructor
  · rintro ⟨p,_,doneBy⟩; have same := sum_run b p univ (by simp)
    exact same.symm.trans (by simp [doneBy])
  · intro total; have h := settle_spec b; cases eq : settle b with
    | none => rw [eq] at h; exact (h.1 total).elim
    | some z => obtain ⟨parts,p⟩ := z; rw [eq] at h; exact ⟨p,h.2.2.1,h.2.2.2.1⟩


end Cslib.Algorithms.Lean.FewestSettlementTransfers
