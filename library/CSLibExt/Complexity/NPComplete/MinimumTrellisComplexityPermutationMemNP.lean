/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumTrellisComplexityPermutationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Minimum trellis complexity under coordinate permutation belongs to NP

A certificate gives the position of each coordinate and Gaussian elimination traces for the
whole matrix and both sides of each cut. A pivot clears its row in every selected column,
including the pivot column. The pivot vector adds exactly one dimension to the residual span,
so checking the local updates and a zero residual certifies the rank in both directions.

The verifier loops only over encoded lists. An empty generator has rank zero on every set;
in this case the binary length need not be polynomially bounded and no permutation is needed.

Source: [N. Kashyap, *Matroid pathwidth and code trellis complexity*
(Corollary 3.3 and Section 4)][kashyap2008matroid] (not read; unverified). The problem
statement in `MinimumTrellisComplexityPermutationDefs` credits this source for the
NP-completeness claim. The membership proof here is independent.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTrellisComplexityPermutation

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)

private abbrev Inst := MinimumTrellisComplexityPermutationInstance
private abbrev Mat := List (List Bool)
private abbrev F := ZMod 2

/-! ### A certifying pivot -/

private def bit (M : Mat) (r j : ℕ) := (M.getD r []).getD j false

private def scalar (b : Bool) : F := if b then 1 else 0

private def vec (k : ℕ) (M : Mat) (j : ℕ) (r : Fin k) : F := scalar (bit M r j)

private noncomputable def rk (n k : ℕ) (P : ℕ → Prop) (M : Mat) :=
  Set.finrank F ((fun j : Fin n => vec k M j) '' {j | P j.val})

private theorem rk_le (n k : ℕ) (P : ℕ → Prop) (M : Mat) : rk n k P M ≤ k := by
  unfold rk Set.finrank
  exact (Submodule.finrank_le _).trans (by simp)

private theorem rk_zero {n k : ℕ} {P : ℕ → Prop} {M : Mat} :
    rk n k P M = 0 ↔ ∀ j : Fin n, P j.val → vec k M j = 0 := by
  rw [rk, Set.finrank, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  simp

private theorem pivot_rank {n k : ℕ} {P : ℕ → Prop} {M N : Mat} (p : Fin n) (r : Fin k)
    (hp : P p.val) (hone : vec k M p r = 1)
    (step : ∀ j : Fin n, P j.val → vec k N j = vec k M j - vec k M j r • vec k M p) :
    rk n k P M = rk n k P N + 1 := by
  let S (A : Mat) := Submodule.span F ((fun j : Fin n => vec k A j) '' {j | P j.val})
  have mem (A : Mat) (j : Fin n) (hj : P j.val) : vec k A j ∈ S A :=
    Submodule.subset_span ⟨j, hj, rfl⟩
  have outside : vec k M p ∉ S N := by
    have zeroAt (v : Fin k → F) (hv : v ∈ S N) : v r = 0 := by
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨j, hj, rfl⟩ := hv
        simp [step j hj, hone]
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => simp [hx]
    exact fun h => one_ne_zero (hone.symm.trans (zeroAt _ h))
  have eq : S M = S N ⊔ Submodule.span F {vec k M p} := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      exact Submodule.mem_sup.mpr ⟨vec k N j, mem N j hj, vec k M j r • vec k M p,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
        by rw [step j hj, sub_add_cancel]⟩
    · refine sup_le (Submodule.span_le.mpr ?_)
        ((Submodule.span_singleton_le_iff_mem ..).mpr (mem M p hp))
      rintro _ ⟨j, hj, rfl⟩
      change vec k N j ∈ S M
      rw [step j hj]
      exact (S M).sub_mem (mem M j hj) ((S M).smul_mem _ (mem M p hp))
  change Module.finrank F (S M) = Module.finrank F (S N) + 1
  rw [eq]
  exact Submodule.finrank_sup_span_singleton outside

/-! ### Local checks on a trace -/

-- The index list contains at least all row and column indices. Extra entries are harmless.
private def Each (u : List ℕ) (n : ℕ) (P : ℕ → Prop) := ∀ j ∈ u, j < n → P j

private def Covers (u : List ℕ) (n : ℕ) := ∀ j < n, j ∈ u

private theorem each_iff {u : List ℕ} {n : ℕ} (h : Covers u n) (P : ℕ → Prop) :
    Each u n P ↔ ∀ j : Fin n, P j.val :=
  ⟨fun f j => f j (h j j.isLt) j.isLt, fun f j _ hj => f ⟨j, hj⟩⟩

private def Same (u : List ℕ) (n k : ℕ) (P : ℕ → Prop) (M N : Mat) :=
  Each u n fun j => P j → Each u k fun r => bit M r j = bit N r j

private def update (M : Mat) (a p r j : ℕ) := bit M r j ^^ (bit M a j && bit M r p)

private def Pivot (u : List ℕ) (n k : ℕ) (P : ℕ → Prop) (M N : Mat) (a p : ℕ) :=
  a < k ∧ p < n ∧ P p ∧ bit M a p = true ∧
    Each u n fun j => P j → Each u k fun r => bit N r j = update M a p r j

-- Pivot row, pivot column and the matrix just before the step. At the end the default
-- empty matrix represents the zero residual, and the claimed rank is the step count.
private abbrev Row := ℕ × ℕ × Mat
private abbrev Trace := ℕ × List Row

private def atStep (L : List Row) (s : ℕ) : Row := L.getD s (0, 0, [])

private def Steps (u : List ℕ) (n k : ℕ) (P : ℕ → Prop) (L : List Row) (d : ℕ) :=
  Each u d fun s => Pivot u n k P (atStep L s).2.2 (atStep L (s + 1)).2.2
    (atStep L s).1 (atStep L s).2.1

private def CheckRank (u : List ℕ) (n k : ℕ) (P : ℕ → Prop) (M : Mat) (T : Trace) :=
  T.1 ≤ k ∧ T.2.length = T.1 ∧ Same u n k P M (atStep T.2 0).2.2 ∧ Steps u n k P T.2 T.1

variable {u : List ℕ} {n k : ℕ} {P : ℕ → Prop} {M N : Mat}

private theorem scalar_inj : Function.Injective scalar := by
  intro a b
  cases a <;> cases b <;> decide

private theorem scalar_update (b c d : Bool) :
    scalar (b ^^ (c && d)) = scalar b - scalar c * scalar d := by
  cases b <;> cases c <;> cases d <;> decide

private theorem same_vec (hn : Covers u n) (hk : Covers u k) (h : Same u n k P M N)
    (j : Fin n) (hj : P j.val) : vec k M j = vec k N j := by
  funext r
  exact congrArg scalar (h j (hn _ j.isLt) j.isLt hj r (hk _ r.isLt) r.isLt)

private theorem pivot_drop (hn : Covers u n) (hk : Covers u k) {a p : ℕ}
    (h : Pivot u n k P M N a p) : rk n k P M = rk n k P N + 1 := by
  obtain ⟨ha, hp, hj, hb, hs⟩ := h
  refine pivot_rank ⟨p, hp⟩ ⟨a, ha⟩ hj (by simp [vec, hb, scalar]) ?_
  intro j hj
  funext r
  change scalar (bit N r j) = scalar (bit M r j) - scalar (bit M a j) * scalar (bit M r p)
  rw [hs j (hn _ j.isLt) j.isLt hj r (hk _ r.isLt) r.isLt]
  exact scalar_update _ _ _

private theorem rank_sound (hn : Covers u n) (hk : Covers u k) {T : Trace}
    (h : CheckRank u n k P M T) : rk n k P M = T.1 := by
  obtain ⟨hd, hl, hm, hs⟩ := h
  have inv (s : ℕ) (h : s ≤ T.1) : rk n k P M = rk n k P (atStep T.2 s).2.2 + s := by
    induction s with
    | zero =>
      rw [Nat.add_zero]
      exact congrArg (Set.finrank F) (Set.image_congr (same_vec hn hk hm))
    | succ s ih =>
      rw [ih (by omega), pivot_drop hn hk (hs s (hk _ (by omega)) h)]
      omega
  rw [inv T.1 le_rfl, atStep, List.getD_eq_default _ _ hl.le, rk_zero.mpr, zero_add]
  intro j _
  funext r
  simp [vec, scalar, bit]

/-! ### Producing a trace of the exact rank -/

private def Rect (n k : ℕ) (A : Mat) := A.length = k ∧ ∀ row ∈ A, row.length = n

private def Small (n k : ℕ) (T : Trace) :=
  T.1 ≤ k ∧ T.2.length = T.1 ∧ ∀ e ∈ T.2, e.1 < k ∧ e.2.1 < n ∧ Rect n k e.2.2

private theorem get_tab {α : Type} (f : Fin n → α) (j : Fin n) (d : α) :
    (List.ofFn f).getD j.val d = f j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem rank_complete (hn : Covers u n) (hk : Covers u k) (hM : Rect n k M)
    (P : ℕ → Prop) : ∃ T, CheckRank u n k P M T ∧ Small n k T := by
  generalize hd : rk n k P M = d
  induction d generalizing M with
  | zero =>
    refine ⟨(0, []), ⟨Nat.zero_le _, rfl, ?_, fun s _ hs => (Nat.not_lt_zero _ hs).elim⟩,
      Nat.zero_le _, rfl, by simp⟩
    intro j _ hj hP r _ hr
    have hz := congrFun (rk_zero.mp hd ⟨j, hj⟩ hP) ⟨r, hr⟩
    apply scalar_inj
    exact hz
  | succ d ih =>
    have hne : ¬ ∀ j : Fin n, P j.val → vec k M j = 0 := fun h => by
      have := rk_zero.mpr h
      omega
    push Not at hne
    obtain ⟨p, hp, hcol⟩ := hne
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hcol
    have hb : bit M a p = true := by
      by_contra h
      exact ha (by simp [vec, scalar, h])
    let N := List.ofFn fun r : Fin k => List.ofFn fun j : Fin n => update M a p r j
    have rect : Rect n k N := by
      refine ⟨List.length_ofFn, ?_⟩
      intro row hrow
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hrow
      exact List.length_ofFn
    have step : Pivot u n k P M N a p := by
      refine ⟨a.isLt, p.isLt, hp, hb, ?_⟩
      intro j _ hj _ r _ hr
      unfold bit N
      rw [get_tab _ ⟨r, hr⟩, get_tab _ ⟨j, hj⟩]
    have hd' : rk n k P N = d := Nat.succ.inj ((pivot_drop hn hk step).symm.trans hd)
    obtain ⟨⟨e, L⟩, ⟨he₀, hl, hm, hs⟩, _, _, hsmall⟩ := ih rect hd'
    have he : rk n k P N = e := rank_sound hn hk (T := (e, L))
      ⟨he₀, hl, hm, hs⟩
    have hbnd : e + 1 ≤ k := by have := rk_le n k P M; omega
    let row : Row := (a, p, M)
    have hlen : (row :: L).length = e + 1 := congrArg Nat.succ hl
    refine ⟨(e + 1, row :: L), ⟨hbnd, hlen, fun _ _ _ _ _ _ _ => rfl, ?_⟩,
      hbnd, hlen, ?_⟩
    · intro s _ h
      cases s with
      | zero =>
        refine ⟨a.isLt, p.isLt, hp, hb, ?_⟩
        intro j hj hj' hP r hr hr'
        exact (hm j hj hj' hP r hr hr').symm.trans (step.2.2.2.2 j hj hj' hP r hr hr')
      | succ s => exact hs s (hk _ (by change s + 1 < e + 1 at h; omega)) (Nat.lt_of_succ_lt_succ h)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact ⟨a.isLt, p.isLt, hM⟩
      · exact hsmall x h

/-! ### Compiling the Gaussian elimination checks to frame loops -/

section Tests

variable {α : Type} [BitstringEncoding α]

private theorem truth {f : α → Bool} (hf : Reads f) : Tests (fun x => f x = true) := by
  obtain ⟨g, hg, eg⟩ := hf
  exact ⟨_, polyHead hg, fun w a hw => by rw [bool_eq_of_decode (eg w a hw)]; rfl⟩

private theorem gate (op : Bool → Bool → Bool) {f g : α → Bool} (hf : Reads f) (hg : Reads g) :
    Reads (fun x => op (f x) (g x)) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  have k := (polyHead ha).combine op (polyHead hb)
  obtain ⟨_, ht, et⟩ := fixed (α := α) true
  obtain ⟨_, hu, eu⟩ := fixed (α := α) false
  refine ⟨_, polyIte k ht hu, fun w x hw => ?_⟩
  simp only [bool_eq_of_decode (ea w x hw), bool_eq_of_decode (eb w x hw), List.headD_cons]
  cases h : op (f x) (g x)
  · exact eu w x hw
  · exact et w x hw

private theorem equalBits {f g : α → Bool} (hf : Reads f) (hg : Reads g) :
    Tests (fun x => f x = g x) := by
  simpa using truth (gate (· == ·) hf hg)

private theorem readBit {A : α → Mat} {r j : α → ℕ} (hA : Reads A) (hr : Reads r) (hj : Reads j) :
    Reads (fun x => bit (A x) (r x) (j x)) := (hA.getD hr []).getD hj false

private theorem eachTest {U : α → List ℕ} {m : α → ℕ} {R : α → ℕ → Prop}
    (hu : Reads U) (hm : Reads m) (h : Tests (fun q : α × ℕ => R q.1 q.2)) :
    Tests (fun x => Each (U x) (m x) (R x)) :=
  hu.all (R := fun x j => j < m x → R x j) ((source.right.lt hm.up).imp h)

-- A selection predicate must be testable on indices read in any inner loop.
private def Selects (S : α → ℕ → Prop) :=
  ∀ {β : Type} [BitstringEncoding β] {f : β → α} {j : β → ℕ},
    Reads f → Reads j → Tests (fun x => S (f x) (j x))

private theorem traceTest {U : α → List ℕ} {m l : α → ℕ} {S : α → ℕ → Prop}
    {A : α → Mat} {T : α → Trace} (hu : Reads U) (hn : Reads m) (hk : Reads l)
    (hs : Selects S) (hA : Reads A) (ht : Reads T) :
    Tests (fun x => CheckRank (U x) (m x) (l x) (S x) (A x) (T x)) := by
  unfold CheckRank Same Steps
  refine (ht.left.le hk).both ((ht.right.lenEq ht.left).both (Tests.both ?_ ?_))
  · refine eachTest hu hn ((hs source.left source.right).imp (eachTest hu.up hk.up ?_))
    have b := (ht.right.getD (fixed 0) (0, 0, [])).right.right
    exact equalBits (readBit hA.up.up source.right source.left.right)
      (readBit b.up.up source.right source.left.right)
  · refine eachTest hu ht.left ?_
    have idx := (source (α := α × ℕ)).right
    have cur := ht.right.up.getD idx (0, 0, [])
    have next := (ht.right.up.getD (idx.add (fixed 1)) (0, 0, [])).right.right
    have a := cur.left
    have p := cur.right.left
    have b := cur.right.right
    unfold Pivot
    refine (a.lt hk.up).both ((p.lt hn.up).both ((hs source.left p).both
      ((truth (readBit b a p)).both (eachTest hu.up hn.up ?_))))
    refine (hs source.left.left source.right).imp (eachTest hu.up.up hk.up.up ?_)
    have r := (source (α := ((α × ℕ) × ℕ) × ℕ)).right
    have j := (source (α := ((α × ℕ) × ℕ) × ℕ)).left.right
    exact equalBits (readBit next.up.up r j) (gate Bool.xor (readBit b.up.up r j)
      (gate Bool.and (readBit b.up.up a.up.up j) (readBit b.up.up r p.up.up)))

end Tests

/-! ### Verification on decoded instances -/

private abbrev Cert := ℕ × List ℕ × List ℕ × Trace × List (Trace × Trace)

private def Indices (u : List ℕ) (n k : ℕ) :=
  (∃ a ∈ u, a = n) ∧ (∃ a ∈ u, a = k) ∧ ∀ a ∈ u, 0 < a → ∃ b ∈ u, b + 1 = a

private def OrderingOK (u : List ℕ) (n : ℕ) (pos : List ℕ) :=
  Each u n fun j => pos.getD j 0 < n ∧
    Each u n fun l => pos.getD j 0 = pos.getD l 0 → j = l

private def Cut (i : Inst) (k : ℕ) (u pos : List ℕ) (d t : ℕ) (z : Trace × Trace) :=
  CheckRank u i.1 k (fun j => pos.getD j 0 < t) i.2.1 z.1 ∧
  CheckRank u i.1 k (fun j => t ≤ pos.getD j 0) i.2.1 z.2 ∧ z.1.1 + z.2.1 ≤ i.2.2 + d

private def readCut (zs : List (Trace × Trace)) (s : ℕ) := zs.getD s ((0, []), (0, []))

private def Body (i : Inst) (k : ℕ) (u pos : List ℕ) (A : Trace) (zs : List (Trace × Trace)) :=
  i.2.1.length = k ∧ Indices u i.1 k ∧ OrderingOK u i.1 pos ∧
  CheckRank u i.1 k (fun _ => True) i.2.1 A ∧
  Each u i.1 fun s => Cut i k u pos A.1 (s + 1) (readCut zs s)

private def Check (i : Inst) (c : Cert) := WellFormed i ∧
  (i.2.1.length = 0 ∨ Body i c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)

private theorem covers_indices (h : Indices u n k) : Covers u n ∧ Covers u k := by
  have down (m : ℕ) (hm : m ∈ u) : Covers u m := by
    induction m with
    | zero => exact fun j hj => (Nat.not_lt_zero _ hj).elim
    | succ m ih =>
      obtain ⟨b, hb, he⟩ := h.2.2 _ hm (Nat.succ_pos _)
      obtain rfl : b = m := Nat.succ.inj he
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact ih hb j hj
      · exact hb
  exact ⟨down n (by simpa using h.1), down k (by simpa using h.2.1)⟩

private theorem order_iff (hn : Covers u n) (pos : List ℕ) : OrderingOK u n pos ↔
    ∃ π : Equiv.Perm (Fin n), ∀ j : Fin n, pos.getD j.val 0 = (π.symm j).val := by
  simp only [OrderingOK, each_iff hn]
  constructor
  · intro h
    let f : Fin n → Fin n := fun j => ⟨pos.getD j.val 0, (h j).1⟩
    have hinj : Function.Injective f := fun j l he => Fin.ext ((h j).2 l (congrArg Fin.val he))
    exact ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)).symm, fun _ => rfl⟩
  · rintro ⟨π, h⟩ j
    rw [h]
    refine ⟨(π.symm j).isLt, fun l => ?_⟩
    rw [h]
    exact fun he => congrArg Fin.val (π.symm.injective (Fin.ext he))

private def Width (i : Inst) (π : Equiv.Perm (Fin i.1)) (t : ℕ) :=
  coordRank i {j | (π.symm j).val < t} + coordRank i {j | t ≤ (π.symm j).val} ≤
    i.2.2 + coordRank i Set.univ

private theorem cut_iff {i : Inst} {pos : List ℕ} {π : Equiv.Perm (Fin i.1)}
    (hpos : ∀ j : Fin i.1, pos.getD j.val 0 = (π.symm j).val) (t : ℕ) :
    rk i.1 i.2.1.length (fun j => pos.getD j 0 < t) i.2.1 +
      rk i.1 i.2.1.length (fun j => t ≤ pos.getD j 0) i.2.1 ≤
        i.2.2 + rk i.1 i.2.1.length (fun _ => True) i.2.1 ↔ Width i π t := by
  simp only [rk, hpos]
  rfl

private theorem empty_feasible {i : Inst} (h : i.2.1.length = 0) :
    MinimumTrellisComplexityPermutationFeasible i := by
  have zero (J : Set (Fin i.1)) : coordRank i J = 0 := by
    unfold coordRank Set.finrank
    exact Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans (by simp [h]))
  exact ⟨Equiv.refl _, fun _ _ _ => by simp [zero]⟩

private theorem sound {i : Inst} {c : Cert} (h : Check i c) :
    WellFormed i ∧ MinimumTrellisComplexityPermutationFeasible i := by
  obtain ⟨k, U, pos, A, zs⟩ := c
  refine ⟨h.1, ?_⟩
  rcases h.2 with h | ⟨hk, hi, ho, ha, cuts⟩
  · exact empty_feasible h
  change i.2.1.length = k at hk
  subst k
  obtain ⟨hn, hk⟩ := covers_indices hi
  obtain ⟨π, hp⟩ := (order_iff hn pos).mp ho
  refine ⟨π, fun t ht ht' => ?_⟩
  obtain _ | s := t
  · omega
  obtain ⟨hl, hr, hw⟩ := cuts s (hn _ ht') ht'
  apply (cut_iff hp (s + 1)).mp
  rw [rank_sound hn hk hl, rank_sound hn hk hr, rank_sound hn hk ha]
  exact hw

private def Bounded (b n : ℕ) (c : Cert) :=
  n ≤ b ∧ c.1 ≤ b ∧ (c.2.1.length ≤ b ∧ ∀ j ∈ c.2.1, j ≤ b) ∧
    (c.2.2.1.length ≤ b ∧ ∀ j ∈ c.2.2.1, j ≤ b) ∧ Small n c.1 c.2.2.2.1 ∧
    c.2.2.2.2.length ≤ b ∧ ∀ z ∈ c.2.2.2.2, Small n c.1 z.1 ∧ Small n c.1 z.2

private theorem complete {i : Inst} {b : ℕ} (hw : WellFormed i)
    (hf : MinimumTrellisComplexityPermutationFeasible i) (hn : i.1 < b) (hk : i.2.1.length < b) :
    ∃ c, Check i c ∧ Bounded b i.1 c := by
  obtain ⟨π, hp⟩ := hf
  let U := List.range b
  let pos := List.ofFn fun j : Fin i.1 => (π.symm j).val
  have hi : Indices U i.1 i.2.1.length := by
    simp only [Indices, U, List.mem_range]
    exact ⟨⟨_, hn, rfl⟩, ⟨_, hk, rfl⟩, fun a ha h => ⟨a - 1, by omega, by omega⟩⟩
  obtain ⟨cn, ck⟩ := covers_indices hi
  have hpos (j : Fin i.1) : pos.getD j.val 0 = (π.symm j).val := get_tab _ j _
  have hr := rank_complete cn ck (M := i.2.1) ⟨rfl, hw.1⟩
  obtain ⟨A, hA, sA⟩ := hr (fun _ => True)
  have segment (s : Fin i.1) : ∃ z : Trace × Trace,
      Cut i i.2.1.length U pos A.1 (s.val + 1) z ∧
      Small i.1 i.2.1.length z.1 ∧ Small i.1 i.2.1.length z.2 := by
    obtain ⟨L, hL, sL⟩ := hr (fun j => pos.getD j 0 < s.val + 1)
    obtain ⟨R, hR, sR⟩ := hr (fun j => s.val + 1 ≤ pos.getD j 0)
    have w := (cut_iff hpos (s.val + 1)).mpr (hp _ (Nat.succ_pos _) s.isLt)
    rw [rank_sound cn ck hL, rank_sound cn ck hR, rank_sound cn ck hA] at w
    exact ⟨(L, R), ⟨hL, hR, w⟩, sL, sR⟩
  choose z hz using segment
  refine ⟨(i.2.1.length, U, pos, A, List.ofFn z),
    ⟨hw, .inr ⟨rfl, hi, (order_iff cn _).mpr ⟨π, hpos⟩, hA, ?_⟩⟩,
    hn.le, hk.le, ⟨List.length_range.le, fun _ h => (List.mem_range.mp h).le⟩,
    ⟨List.length_ofFn.le.trans hn.le, ?_⟩, sA, List.length_ofFn.le.trans hn.le, ?_⟩
  · intro s _ hs
    change Cut i _ _ _ _ _ (readCut (List.ofFn z) s)
    rw [readCut, get_tab _ ⟨s, hs⟩]
    exact (hz _).1
  · intro j hj
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hj
    exact (π.symm l).isLt.le.trans hn.le
  · intro y hy
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hy
    exact (hz s).2

/-! ### Polynomial time for the complete check -/

private theorem cutTest {α : Type} [BitstringEncoding α] {i : α → Inst}
    {k t d : α → ℕ} {u pos : α → List ℕ} {z : α → Trace × Trace}
    (hi : Reads i) (hk : Reads k) (hu : Reads u) (hp : Reads pos) (hd : Reads d)
    (ht : Reads t) (hz : Reads z) :
    Tests (fun x => Cut (i x) (k x) (u x) (pos x) (d x) (t x) (z x)) := by
  have left : Selects (fun x j => (pos x).getD j 0 < t x) := by
    intro β _ f j h g
    exact ((h.comp hp).getD g 0).lt (h.comp ht)
  have right : Selects (fun x j => t x ≤ (pos x).getD j 0) := by
    intro β _ f j h g
    exact (h.comp ht).le ((h.comp hp).getD g 0)
  exact (traceTest hu hi.left hk left hi.right.left hz.left).both
    ((traceTest hu hi.left hk right hi.right.left hz.right).both
      ((hz.left.left.add hz.right.left).le (hi.right.right.add hd)))

private theorem checkTest : Tests (fun x : Inst × Cert => Check x.1 x.2) := by
  have i := (source (α := Inst × Cert)).left
  have c := (source (α := Inst × Cert)).right
  have k := c.left
  have u := c.right.left
  have pos := c.right.right.left
  have A := c.right.right.right.left
  have zs := c.right.right.right.right
  have wf : Tests (fun x : Inst × Cert => WellFormed x.1) := by
    unfold WellFormed
    exact (i.right.left.all (source.right.lenEq i.left.up)).both ((fixed 0).lt i.right.right)
  have hbody : Tests (fun x : Inst × Cert =>
      Body x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
    unfold Body Indices OrderingOK
    refine (i.right.left.lenEq k).both (Tests.both ?_ (Tests.both ?_ (Tests.both ?_ ?_)))
    · refine (u.ex (source.right.eq i.left.up)).both ((u.ex (source.right.eq k.up)).both
        (u.all (((fixed 0).lt source.right).imp (u.up.ex ?_))))
      exact (source.right.add (fixed 1)).eq source.left.right
    · refine eachTest u i.left (((pos.up.getD source.right 0).lt i.left.up).both
        (eachTest u.up i.left.up ?_))
      exact ((pos.up.up.getD source.left.right 0).eq (pos.up.up.getD source.right 0)).imp
        (source.left.right.eq source.right)
    · refine traceTest u i.left k ?_ i.right.left A
      intro β _ _ _ _ _
      simpa using ((fixed (α := β) 0).eq (fixed 0))
    · exact eachTest u i.left (cutTest i.up k.up u.up pos.up A.left.up
        (source.right.add (fixed 1)) (zs.up.getD source.right ((0, []), (0, []))))
  unfold Check
  apply wf.both
  simpa only [imp_iff_not_or, not_not] using (i.right.left.lenEq (fixed 0)).neg.imp hbody

/-! ### Bounding the encoded certificate

Count the framing at each level of the certificate type. Using the same expressions over
naturals and polynomials avoids any estimate on the growth of the binary width bound.
-/

section Costs

variable {R : Type} [Semiring R]

private def pairCost (a b : R) := a + a + 1 + b
private def listCost (n a : R) := n * (a + a + 1)

private def traceCost (b : R) :=
  pairCost b (listCost b (pairCost b (pairCost b (listCost b (listCost b 1)))))

private def certCost (b : R) :=
  pairCost b (pairCost (listCost b b) (pairCost (listCost b b)
    (pairCost (traceCost b) (listCost b (pairCost (traceCost b) (traceCost b))))))

end Costs

private def Short {α : Type} [BitstringEncoding α] (b : ℕ) (a : α) := (bitEncode a).length ≤ b

private theorem short_nat {a b : ℕ} (h : a ≤ b) : Short b a := by
  rw [Short, BinaryNatEncoding.length_bitEncode]
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans h

private theorem short_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α} {b : β} {s t : ℕ} (ha : Short s a) (hb : Short t b) : Short (pairCost s t) (a, b) := by
  change (delimit (bitEncode a) ++ bitEncode b).length ≤ _
  rw [List.length_append, length_delimit, pairCost]
  unfold Short at ha hb
  omega

private theorem short_list {α : Type} [BitstringEncoding α] {l : List α} {b m : ℕ}
    (hl : l.length ≤ b) (he : ∀ x ∈ l, Short m x) : Short (listCost b m) l := by
  apply le_trans (b := listCost l.length m) _ (Nat.mul_le_mul_right _ hl)
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := he x (by simp)
    have ht := ih (by simp at hl; omega) (fun y hy => he y (by simp [hy]))
    change (delimit (bitEncode x) ++ bitEncode xs).length ≤ _
    rw [List.length_append, length_delimit, listCost, List.length_cons, Nat.add_mul, Nat.one_mul]
    unfold Short at hx ht
    unfold listCost at ht
    omega

private theorem short_trace {b : ℕ} {T : Trace} (hn : n ≤ b) (hk : k ≤ b) (h : Small n k T) :
    Short (traceCost b) T := by
  obtain ⟨hd, hl, hs⟩ := h
  refine short_pair (short_nat (hd.trans hk)) (short_list (hl.le.trans (hd.trans hk)) ?_)
  intro e he
  obtain ⟨hr, hj, hm, rows⟩ := hs e he
  refine short_pair (short_nat (hr.le.trans hk)) (short_pair (short_nat (hj.le.trans hn))
    (short_list (hm.le.trans hk) ?_))
  exact fun row hrow => short_list ((rows row hrow).le.trans hn) (fun bit _ => le_rfl)

private theorem short_cert {b : ℕ} {c : Cert} (h : Bounded b n c) : Short (certCost b) c := by
  obtain ⟨hn, hk, ⟨hu, hU⟩, ⟨hp, hP⟩, ha, hz, hZ⟩ := h
  refine short_pair (short_nat hk) (short_pair (short_list hu fun j h => short_nat (hU j h))
    (short_pair (short_list hp fun j h => short_nat (hP j h))
      (short_pair (short_trace hn hk ha) (short_list hz ?_))))
  intro z h
  exact short_pair (short_trace hn hk (hZ z h).1) (short_trace hn hk (hZ z h).2)

private theorem short_witness {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : MinimumTrellisComplexityPermutationFeasible i) :
    ∃ c, Check i c ∧ Short (certCost (x.length + 1)) c := by
  by_cases h : i.2.1.length = 0
  · refine ⟨(0, [], [], (0, []), []), ⟨hw, .inl h⟩, short_cert (n := 0) ?_⟩
    simp [Bounded, Small]
  have hk : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : i.1 ≤ x.length := by
    have hg := (decode_pair_fields (decode_pair_fields hx).2).1
    have hb := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hg
    have hr : i.2.1.map List.length = i.2.1.map (fun _ => i.1) := List.map_congr_left hw.1
    rw [hr, List.map_const', List.sum_replicate, smul_eq_mul] at hb
    have := Nat.le_mul_of_pos_left i.1 (Nat.pos_of_ne_zero h)
    have := length_frames x
    have := length_frames (afterFrame x)
    omega
  obtain ⟨c, hc, hl⟩ := complete hw hf (Nat.lt_succ_of_le hn) (Nat.lt_succ_of_le hk)
  exact ⟨c, hc, short_cert hl⟩

/-! ### Verification on arbitrary bit strings -/

private def verify (g : List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    g (delimit q.1 ++ q.2)

private theorem polyVerify {g : List Bool → Bool} (hg : IsPolyTime g) : IsPolyTime (verify g) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hi : PolyDecodable Inst := by
    repeat' first | exact polyDecodable_nat | exact polyDecodable_bool | apply polyDecodable_prod
                  | apply polyDecodable_list
  have hc : PolyDecodable Cert := by
    repeat' first | exact polyDecodable_nat | exact polyDecodable_bool | apply polyDecodable_prod
                  | apply polyDecodable_list
  have h := ((hi _ hx).combine Bool.and (hc _ hw)).combine Bool.and ((polyPack hx hw).comp hg)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumTrellisComplexityPermutation_mem_NP :
    minimumTrellisComplexityPermutationDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨g, hg, he⟩ := checkTest.pair
  refine ⟨certCost (Polynomial.X + 1), verify g, polyVerify hg, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [minimumTrellisComplexityPermutationDec, hx, verify]
  | some i =>
    simp only [minimumTrellisComplexityPermutationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := short_witness hx hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa only [Short, certCost, traceCost, pairCost, listCost, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one] using hlen
      · simpa only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and] using
          (he hx (bitDecode_bitEncode c)).mpr hc
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        exact sound ((he hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.MinimumTrellisComplexityPermutation
