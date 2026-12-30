/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.LoopInstance

/-!
# Polygon systems

A polygon system consists of a port permutation, a potential, and closed routes of `m + 1` switches,
given by the switches they visit and the odd ports they leave by. `PolySystemL` lists its
conditions; one is that each route is determined by `k`, backward, or forward with `m > 0`. For
finitely many routes, the least cost at cutoff `.finite m` of the circular instance of the
permutation is `4 n - 2 a`, where `n` is the number of switches and `a` the largest number of routes
no two of which share an odd port. The switches may be the entries of a list without repetitions,
numbered by position.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance.Internal

open SimpleGraph Finset

/-- A system of routes over a port permutation: each route visits `m + 1` distinct switches and
leaves each one by an odd port that leads to the next, and the last one by an odd port that leads to
the first; the potential changes by `1 - (m + 1) k` along the duplicated adjacency of each odd port;
`k` is `1` on the last port of each route and `0` on its other ports; every port with `k = 1` is the
last port of a route; each route is determined backward or forward. -/
private structure PolySystem (n m : ℕ) (nx pv : ℕ → ℕ → ℕ × ℕ) (φ : ℕ → ℤ) (k : ℕ → ℕ → ℕ)
    (ι : Type) (sqs : ι → Fin (m + 1) → ℕ) (outc : ι → Fin (m + 1) → ℕ) : Prop where
  perm : PortPerm n nx pv
  pot : ∀ q c, q < n → c < 2 → φ (nx q c).1 = φ q + 1 - (m + 1 : ℕ) * k q c
  sqs_lt : ∀ p j, sqs p j < n
  outc_lt : ∀ p j, outc p j < 2
  next : ∀ p j, (nx (sqs p j) (outc p j)).1 = sqs p (j + 1)
  inj : ∀ p, Function.Injective (sqs p)
  k_out : ∀ p j, k (sqs p j) (outc p j) = if j = Fin.last m then 1 else 0
  wrap : ∀ q c, q < n → c < 2 → k q c = 1 → ∃ p, sqs p (Fin.last m) = q ∧ outc p (Fin.last m) = c
  det : ∀ p, (∀ (i : Fin m) q c, q < n → c < 2 → k q c = 0 → (nx q c).1 = sqs p i.succ →
      q = sqs p i.castSucc ∧ c = outc p i.castSucc) ∨
    (0 < m ∧ ∀ (i : Fin m) c, c < 2 → k (sqs p i.castSucc) c = 0 → c = outc p i.castSucc)

/-- No two routes of `F` leave a switch by the same odd port. -/
private def PortDisjoint {ι : Type} {m : ℕ} (sqs : ι → Fin (m + 1) → ℕ) (outc : ι → Fin (m + 1) → ℕ)
    (F : Finset ι) : Prop :=
  ∀ p ∈ F, ∀ p' ∈ F, p ≠ p' → ∀ j j', (sqs p j, outc p j) ≠ (sqs p' j', outc p' j')

private theorem oddIdx_inj {q c q' c' : ℕ} (hc : c < 2) (hc' : c' < 2)
    (h : oddIdx q c = oddIdx q' c') :
    q = q' ∧ c = c' := by
  unfold oddIdx at h; omega

section Translate

variable {n m : ℕ} {nx pv : ℕ → ℕ → ℕ × ℕ} {φ : ℕ → ℤ} {k : ℕ → ℕ → ℕ} {ι : Type}
  {sqs : ι → Fin (m + 1) → ℕ} {outc : ι → Fin (m + 1) → ℕ}

/-- The polygon of a route. -/
private def PolySystem.poly (hS : PolySystem n m nx pv φ k ι sqs outc) (p : ι) :
    Polygon m (familyCount (portInstance n nx)) where
  sqs j := ⟨sqs p j, by have := hS.sqs_lt p j; have := familyCount_portInstance n nx; omega⟩
  out j := ⟨oddIdx (sqs p j) (outc p j), by
    have := hS.sqs_lt p j; have := hS.outc_lt p j; have := familyCount_portInstance n nx
    unfold oddIdx; omega⟩

private theorem PolySystem.poly_out_val (hS : PolySystem n m nx pv φ k ι sqs outc) (p : ι) (j) :
    ((hS.poly p).out j).val = oddIdx (sqs p j) (outc p j) := rfl

private theorem PolySystem.dp_val (hS : PolySystem n m nx pv φ k ι sqs outc)
    (x : Fin (2 * (2 * familyCount (portInstance n nx)))) (hx : x.val % 2 = 1) :
    (dp (alternating_portInstance hS.perm) x).val / 4 = (nx (x.val / 4) (x.val / 2 % 2)).1 := by
  rw [dp_odd hS.perm x hx]
  have := hS.perm.lt (x.val / 4) (x.val / 2 % 2) div_four_lt (Nat.mod_lt _ (by omega))
  unfold evenIdx; omega

private theorem PolySystem.valid (hS : PolySystem n m nx pv φ k ι sqs outc) (p : ι) :
    (hS.poly p).Valid (alternating_portInstance hS.perm)
      (fun x => k (x.val / 4) (x.val / 2 % 2)) where
  odd j := by rw [poly_out_val]; unfold oddIdx; omega
  sq_out j := by
    apply Fin.ext
    simp only [sq, PolySystem.poly]
    have := hS.outc_lt p j
    unfold oddIdx; omega
  next j := by
    apply Fin.ext
    simp only [sq]
    rw [hS.dp_val _ (by rw [poly_out_val]; unfold oddIdx; omega), poly_out_val]
    have := hS.outc_lt p j
    rw [show oddIdx (sqs p j) (outc p j) / 4 = sqs p j by unfold oddIdx; omega,
      show oddIdx (sqs p j) (outc p j) / 2 % 2 = outc p j by unfold oddIdx; omega, hS.next]
    rfl
  inj i j h := hS.inj p (congrArg Fin.val h)
  k_out j := by
    simp only [poly_out_val]
    have := hS.outc_lt p j
    rw [show oddIdx (sqs p j) (outc p j) / 4 = sqs p j by unfold oddIdx; omega,
      show oddIdx (sqs p j) (outc p j) / 2 % 2 = outc p j by unfold oddIdx; omega, hS.k_out]

private theorem PolySystem.oddVal {n : ℕ} (x : Fin (2 * (2 * n))) (hx : x.val % 2 = 1) :
    x.val = oddIdx (x.val / 4) (x.val / 2 % 2) := by
  unfold oddIdx; omega

private theorem PolySystem.det' (hS : PolySystem n m nx pv φ k ι sqs outc) (p : ι) :
    (hS.poly p).Back (alternating_portInstance hS.perm) (fun x => k (x.val / 4) (x.val / 2 % 2)) ∨
      (0 < m ∧ (hS.poly p).Fwd (fun x => k (x.val / 4) (x.val / 2 % 2))) := by
  rcases hS.det p with hB | ⟨hm, hF⟩
  · left
    intro i y hy hk hsq
    have hsq' := congrArg Fin.val hsq
    simp only [sq, PolySystem.poly] at hsq'
    rw [hS.dp_val y hy] at hsq'
    obtain ⟨h1, h2⟩ := hB i (y.val / 4) (y.val / 2 % 2) div_four_lt (Nat.mod_lt _ (by omega)) hk
      hsq'
    apply Fin.ext
    rw [poly_out_val, PolySystem.oddVal y hy, h1, h2]
  · right
    refine ⟨hm, fun i y hy hk hsq => ?_⟩
    have hsq' := congrArg Fin.val hsq
    simp only [sq, PolySystem.poly] at hsq'
    simp only at hk
    rw [hsq'] at hk
    have h2 := hF i (y.val / 2 % 2) (Nat.mod_lt _ (by omega)) hk
    apply Fin.ext
    rw [poly_out_val, PolySystem.oddVal y hy, hsq', h2]

/-- **The least cost of a polygon system.** With finitely many routes, some resolution of the
circular instance costs at most `b` at cutoff `.finite m` exactly when some routes `F` no two of
which share an odd port have `4 n - 2 |F| ≤ b`. -/
private theorem PolySystem.cost_iff [Finite ι] (hS : PolySystem n m nx pv φ k ι sqs outc) (b : ℤ) :
    (∃ c, resolutionCost (.finite m) (portInstance n nx) c ≤ b) ↔
      ∃ F : Finset ι, PortDisjoint sqs outc F ∧ 4 * (n : ℤ) - 2 * F.card ≤ b := by
  have hfc := familyCount_portInstance n nx
  have hi : (portInstance n nx).2.1 = loopList (familyCount (portInstance n nx)) := by
    rw [hfc]; rfl
  have key := Internal.cost_iff (portInstance n nx) hi (alternating_portInstance hS.perm) m
    (fun q => φ q.val) (fun x => k (x.val / 4) (x.val / 2 % 2)) (by
      intro x hx
      simp only [sq]
      rw [hS.dp_val x hx]
      exact hS.pot _ _ div_four_lt (Nat.mod_lt _ (by omega)))
    hS.poly hS.valid hS.det' (by
      intro x hx hk
      obtain ⟨p, h1, h2⟩ := hS.wrap (x.val / 4) (x.val / 2 % 2) div_four_lt
        (Nat.mod_lt _ (by omega)) hk
      refine ⟨p, Fin.ext ?_⟩
      rw [poly_out_val, h1, h2, ← PolySystem.oddVal x hx]) b
  rw [key]
  have hdisj : ∀ F : Finset ι, NoSharedPort hS.poly F ↔ PortDisjoint sqs outc F := by
    intro F
    constructor
    · intro h p hp p' hp' hne j j' he
      apply h p hp p' hp' hne j j'
      apply Fin.ext
      rw [poly_out_val, poly_out_val]
      simp only [Prod.mk.injEq] at he
      rw [he.1, he.2]
    · intro h p hp p' hp' hne j j' he
      have := congrArg Fin.val he
      rw [poly_out_val, poly_out_val] at this
      obtain ⟨h1, h2⟩ := oddIdx_inj (hS.outc_lt p j) (hS.outc_lt p' j') this
      exact h p hp p' hp' hne j j' (by rw [h1, h2])
  simp only [hdisj, hfc]

end Translate

/-! ### Systems on listed nodes -/

/-- A polygon system on the entries of a list: a port permutation `nx` with inverse `pv`, a
potential `φ`, numbers `k`, and routes that visit the switches `sqs` and leave them by the odd ports
`outc`. -/
structure PolySystemL (V : Type) (nodes : List V) (m : ℕ) (nx pv : V → ℕ → V × ℕ) (φ : V → ℤ)
    (k : V → ℕ → ℕ) (ι : Type) (sqs : ι → Fin (m + 1) → V) (outc : ι → Fin (m + 1) → ℕ) :
    Prop where
  /-- The list has no repetitions. -/
  nodup : nodes.Nodup
  /-- `nx` maps ports to ports. -/
  nx_mem : ∀ v ∈ nodes, ∀ c < 2, (nx v c).1 ∈ nodes ∧ (nx v c).2 < 2
  /-- `pv` maps ports to ports. -/
  pv_mem : ∀ v ∈ nodes, ∀ c < 2, (pv v c).1 ∈ nodes ∧ (pv v c).2 < 2
  /-- `pv` undoes `nx`. -/
  left : ∀ v ∈ nodes, ∀ c < 2, pv (nx v c).1 (nx v c).2 = (v, c)
  /-- `nx` undoes `pv`. -/
  right : ∀ v ∈ nodes, ∀ c < 2, nx (pv v c).1 (pv v c).2 = (v, c)
  /-- The potential changes by `1 - (m + 1) k` along each adjacency. -/
  pot : ∀ v ∈ nodes, ∀ c < 2, φ (nx v c).1 = φ v + 1 - (m + 1 : ℕ) * k v c
  /-- Routes visit switches of the list. -/
  sqs_mem : ∀ p j, sqs p j ∈ nodes
  /-- Routes leave switches by ports `0` and `1`. -/
  outc_lt : ∀ p j, outc p j < 2
  /-- The port by which a route leaves a switch leads to its next switch. -/
  next : ∀ p j, (nx (sqs p j) (outc p j)).1 = sqs p (j + 1)
  /-- The switches of a route are distinct. -/
  inj : ∀ p, Function.Injective (sqs p)
  /-- `k` is `1` on the last port of a route and `0` on its other ports. -/
  k_out : ∀ p j, k (sqs p j) (outc p j) = if j = Fin.last m then 1 else 0
  /-- Every port with `k = 1` is the last port of a route. -/
  wrap : ∀ v ∈ nodes, ∀ c < 2, k v c = 1 → ∃ p, sqs p (Fin.last m) = v ∧ outc p (Fin.last m) = c
  /-- Each route is determined backward or forward. -/
  det : ∀ p, (∀ (i : Fin m), ∀ v ∈ nodes, ∀ c < 2, k v c = 0 → (nx v c).1 = sqs p i.succ →
      v = sqs p i.castSucc ∧ c = outc p i.castSucc) ∨
    (0 < m ∧ ∀ (i : Fin m) c, c < 2 → k (sqs p i.castSucc) c = 0 → c = outc p i.castSucc)

section Transfer

variable {V : Type} [DecidableEq V] {nodes : List V} {m : ℕ} {nx pv : V → ℕ → V × ℕ}
  {φ : V → ℤ} {k : V → ℕ → ℕ} {ι : Type} {sqs : ι → Fin (m + 1) → V}
  {outc : ι → Fin (m + 1) → ℕ}

/-- The port map on positions that `nx` gives. -/
def nxL (nodes : List V) (d : V) (nx : V → ℕ → V × ℕ) (q c : ℕ) : ℕ × ℕ :=
  (nodes.idxOf (nx (nodes.getD q d) c).1, (nx (nodes.getD q d) c).2)

omit [DecidableEq V] in
private theorem getD_mem {d : V} {q : ℕ} (hq : q < nodes.length) : nodes.getD q d ∈ nodes := by
  rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq

/-- In a list without repetitions, the entry at a position less than the length has this
position. -/
theorem idxOf_getD (hn : nodes.Nodup) {d : V} {q : ℕ} (hq : q < nodes.length) :
    nodes.idxOf (nodes.getD q d) = q := by
  rw [List.getD_eq_getElem _ _ hq]; exact hn.idxOf_getElem q hq

/-- The entry of a list at the position of one of its entries is this entry. -/
theorem getD_idxOf {d v : V} (hv : v ∈ nodes) : nodes.getD (nodes.idxOf v) d = v := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hv)]
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)

/-- **A polygon system on the entries of a list gives one on their positions.** -/
private theorem PolySystemL.toPolySystem (hS : PolySystemL V nodes m nx pv φ k ι sqs outc) (d : V) :
    PolySystem nodes.length m (nxL nodes d nx) (nxL nodes d pv) (fun q => φ (nodes.getD q d))
      (fun q c => k (nodes.getD q d) c) ι (fun p j => nodes.idxOf (sqs p j)) outc where
  perm := {
    lt := fun q c hq hc => ⟨List.idxOf_lt_length_of_mem (hS.nx_mem _ (getD_mem hq) c hc).1,
      (hS.nx_mem _ (getD_mem hq) c hc).2⟩
    lt' := fun q c hq hc => ⟨List.idxOf_lt_length_of_mem (hS.pv_mem _ (getD_mem hq) c hc).1,
      (hS.pv_mem _ (getD_mem hq) c hc).2⟩
    left := fun q c hq hc => by
      simp only [nxL]
      rw [getD_idxOf (hS.nx_mem _ (getD_mem hq) c hc).1, hS.left _ (getD_mem hq) c hc,
        idxOf_getD hS.nodup hq]
    right := fun q c hq hc => by
      simp only [nxL]
      rw [getD_idxOf (hS.pv_mem _ (getD_mem hq) c hc).1, hS.right _ (getD_mem hq) c hc,
        idxOf_getD hS.nodup hq] }
  pot q c hq hc := by
    simp only [nxL]
    rw [getD_idxOf (hS.nx_mem _ (getD_mem hq) c hc).1]
    exact hS.pot _ (getD_mem hq) c hc
  sqs_lt p j := List.idxOf_lt_length_of_mem (hS.sqs_mem p j)
  outc_lt := hS.outc_lt
  next p j := by
    simp only [nxL]
    rw [getD_idxOf (hS.sqs_mem p j), hS.next]
  inj p i j h := hS.inj p ((List.idxOf_inj (hS.sqs_mem p i)).mp h)
  k_out p j := by
    show k (nodes.getD (nodes.idxOf (sqs p j)) d) (outc p j) = _
    rw [getD_idxOf (hS.sqs_mem p j)]
    exact hS.k_out p j
  wrap q c hq hc hk := by
    obtain ⟨p, h1, h2⟩ := hS.wrap _ (getD_mem hq) c hc hk
    exact ⟨p, by rw [h1, idxOf_getD hS.nodup hq], h2⟩
  det p := by
    rcases hS.det p with hB | ⟨hm, hF⟩
    · left
      intro i q c hq hc hk hn
      simp only [nxL] at hn
      have hm' := (hS.nx_mem _ (getD_mem (d := d) hq) c hc).1
      have hn' := (List.idxOf_inj hm').mp hn
      obtain ⟨h1, h2⟩ := hB i _ (getD_mem hq) c hc hk hn'
      exact ⟨by rw [← h1, idxOf_getD hS.nodup hq], h2⟩
    · right
      refine ⟨hm, fun i c hc hk => ?_⟩
      change k (nodes.getD (nodes.idxOf (sqs p i.castSucc)) d) c = 0 at hk
      rw [getD_idxOf (hS.sqs_mem p _)] at hk
      exact hF i c hc hk

/-- A polygon system on the entries of a list gives a port permutation on their positions. -/
theorem PolySystemL.portPerm (hS : PolySystemL V nodes m nx pv φ k ι sqs outc) (d : V) :
    PortPerm nodes.length (nxL nodes d nx) (nxL nodes d pv) := (hS.toPolySystem d).perm

/-- **The least cost of a polygon system on a list.** With finitely many routes, some resolution of
the circular instance on the positions of the list costs at most `b` at cutoff `.finite m` exactly
when some routes `F` no two of which leave a switch by the same port have `4 n - 2 |F| ≤ b`, where
`n` is the length of the list. -/
theorem PolySystemL.cost_iff [Finite ι] (hS : PolySystemL V nodes m nx pv φ k ι sqs outc)
    (d : V) (b : ℤ) :
    (∃ c, resolutionCost (.finite m) (portInstance nodes.length (nxL nodes d nx)) c ≤ b) ↔
      ∃ F : Finset ι, (∀ p ∈ F, ∀ p' ∈ F, p ≠ p' → ∀ j j',
        (sqs p j, outc p j) ≠ (sqs p' j', outc p' j')) ∧
        4 * (nodes.length : ℤ) - 2 * F.card ≤ b := by
  rw [(hS.toPolySystem d).cost_iff b]
  constructor
  · rintro ⟨F, hF, hb⟩
    refine ⟨F, fun p hp p' hp' hne j j' he => hF p hp p' hp' hne j j' ?_, hb⟩
    simp only [Prod.mk.injEq] at he ⊢
    rw [he.1, he.2]; exact ⟨rfl, rfl⟩
  · rintro ⟨F, hF, hb⟩
    refine ⟨F, fun p hp p' hp' hne j j' he => hF p hp p' hp' hne j j' ?_, hb⟩
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨(List.idxOf_inj (hS.sqs_mem p j)).mp he.1, he.2⟩

end Transfer

end Cslib.Bioinformatics.SigmaKDoubleDistance.Internal
