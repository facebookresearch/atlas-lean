/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachineDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to CODE GENERATION ON A ONE-REGISTER MACHINE

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), pp. 272-273, problem [PO4]
CODE GENERATION ON A ONE-REGISTER MACHINE;
J. Bruno and R. Sethi, "Code generation for a one-register machine", Journal of
the ACM 23 (1976), 502-510, doi:10.1145/321958.321971.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachine

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

private abbrev Bits := List Bool
private abbrev Arcs := List (ℕ × ℕ)
private abbrev Inst := CodeGenerationOnAOneRegisterMachineInstance
private abbrev Matrix := ℕ → ℕ → Bool

private def pos (n v j : ℕ) := j * n + v

-- Each row has a private leaf at level 0, a shared value at 1 and a root at n + 3.
-- Level 3 reads both levels 1 and 2. Level w + 4 also reads neighbour w's shared value.
private def row (n : ℕ) (A : Matrix) (v : ℕ) : Arcs :=
  (List.range (n + 3)).map (fun j => (pos n v (j + 1), pos n v j)) ++
    (pos n v 3, pos n v 1) :: (List.range n).flatMap fun w =>
      if A v w then [(pos n v (w + 4), pos n w 1)] else []

private def target (n k : ℕ) (A : Matrix) : Inst :=
  ((n + 4) * n + 1, (List.range n).flatMap (row n A), n * (n + 6) + k)

private def Covered {n : ℕ} (A : Matrix) (S : Finset (Fin n)) :=
  ∀ v w : Fin n, A v w = true → v ∈ S ∨ w ∈ S

private def side {n : ℕ} (A : Matrix) (v : Fin n) (j : ℕ) (w : Fin n) : Prop :=
  (j = 2 ∧ w = v) ∨ (j = w.val + 3 ∧ A v w = true)

private structure Layout (i : Inst) (n : ℕ) (A : Matrix) where
  p : Fin n → ℕ → Fin i.1
  inj : ∀ {v w j l}, j ≤ n + 3 → l ≤ n + 3 → p v j = p w l → v = w ∧ j = l
  initial : ∀ v x, ¬ (Graph i).Adj (p v 0) x
  step : ∀ v j, j < n + 3 → ∀ x, (Graph i).Adj (p v (j + 1)) x ↔
    x = p v j ∨ ∃ w, side A v j w ∧ x = p w 1
  final : ∀ v x, ¬ (Graph i).Adj x (p v (n + 3))
  roots : ∀ x, (∀ y, ¬ (Graph i).Adj y x) → (∀ y, ¬ (Graph i).Adj x y) ∨ ∃ v, x = p v (n + 3)

variable {n k : ℕ} {A : Matrix} {i : Inst}

private theorem pos_lt {v w j l : ℕ} (hv : v < n) (hj : j < l) : pos n v j < pos n w l := by
  have h := Nat.mul_le_mul_right n hj
  rw [Nat.succ_mul] at h
  unfold pos
  omega

private theorem pos_inj {v w j l : ℕ} (hv : v < n) (hw : w < n) (h : pos n v j = pos n w l) :
    v = w ∧ j = l := by
  rcases lt_trichotomy j l with hl | rfl | hl
  · exact absurd h (pos_lt hv hl).ne
  · exact ⟨Nat.add_left_cancel h, rfl⟩
  · exact absurd h (pos_lt hw hl).ne'

private theorem row_spec (v : Fin n) (x y : ℕ) :
    (x, y) ∈ row n A v ↔ ∃ j, j < n + 3 ∧ x = pos n v (j + 1) ∧
      (y = pos n v j ∨ ∃ w : Fin n, side A v j w ∧ y = pos n w 1) := by
  simp only [row, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq, List.mem_cons,
    List.mem_flatMap]
  constructor
  · rintro (⟨j, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨w, hw, h⟩)
    · exact ⟨j, hj, rfl, .inl rfl⟩
    · exact ⟨2, by omega, rfl, .inr ⟨v, .inl ⟨rfl, rfl⟩, rfl⟩⟩
    · split at h
      · rename_i ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact ⟨w + 3, by omega, rfl, .inr ⟨⟨w, hw⟩, .inr ⟨rfl, ha⟩, rfl⟩⟩
      · contradiction
  · rintro ⟨j, hj, rfl, rfl | ⟨w, (⟨rfl, rfl⟩ | ⟨rfl, ha⟩), rfl⟩⟩
    · exact .inl ⟨j, hj, rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨w, w.isLt, by simp [ha]⟩)

private theorem row_nodup (A : Matrix) (v : Fin n) : (row n A v).Nodup := by
  have tailmem {e : ℕ × ℕ} {w : ℕ}
      (h : e ∈ (if A v w then [(pos n v (w + 4), pos n w 1)] else [])) :
      e = (pos n v (w + 4), pos n w 1) := by split at h <;> simp_all
  rw [row, List.nodup_append, List.nodup_cons, List.nodup_flatMap]
  refine ⟨List.nodup_range.map (fun a b h => (pos_inj v.isLt v.isLt (Prod.mk.inj h).2).2),
    ⟨?_, fun w _ => by split <;> simp, ?_⟩, ?_⟩
  · intro h
    obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp h
    have := (pos_inj v.isLt v.isLt (Prod.mk.inj (tailmem hw)).1).2
    omega
  · apply List.nodup_range.pairwise_of_forall_ne
    intro a _ b _ hab e he he'
    have := (pos_inj v.isLt v.isLt (Prod.mk.inj ((tailmem he).symm.trans (tailmem he'))).1).2
    omega
  · intro e he e' he' hEq
    subst e'
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    rcases List.mem_cons.mp he' with h | h
    · have := (pos_inj v.isLt v.isLt (Prod.mk.inj h).1).2
      have := (pos_inj v.isLt v.isLt (Prod.mk.inj h).2).2
      omega
    · obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
      have := (pos_inj v.isLt v.isLt (Prod.mk.inj (tailmem h)).1).2
      have := (pos_inj v.isLt (List.mem_range.mp hw) (Prod.mk.inj (tailmem h)).2).2
      omega

private theorem layout_target (hn : 0 < n) (k : ℕ) (A : Matrix) :
    WellFormed (target n k A) ∧ Nonempty (Layout (target n k A) n A) := by
  let I := target n k A
  have spec (x y : ℕ) : (x, y) ∈ I.2.1 ↔ ∃ v : Fin n, ∃ j, j < n + 3 ∧ x = pos n v (j + 1) ∧
      (y = pos n v j ∨ ∃ w : Fin n, side A v j w ∧ y = pos n w 1) := by
    change (x, y) ∈ (List.range n).flatMap (row n A) ↔ _
    rw [List.mem_flatMap]
    simpa only [Fin.exists_iff, List.mem_range, exists_prop] using
      (show (∃ v : Fin n, (x, y) ∈ row n A v) ↔ _ from exists_congr fun v => row_spec v x y)
  have bound (v : Fin n) {j : ℕ} (h : j ≤ n + 3) : pos n v j < I.1 := by
    have := pos_lt (w := 0) v.isLt (show j < n + 4 by omega)
    change _ < (n + 4) * n + 1
    unfold pos at *
    omega
  let p (v : Fin n) (j : ℕ) : Fin I.1 :=
    ⟨pos n v j % I.1, Nat.mod_lt _ (by change 0 < (n + 4) * n + 1; omega)⟩
  have val (v : Fin n) {j : ℕ} (h : j ≤ n + 3) : (p v j).val = pos n v j :=
    Nat.mod_eq_of_lt (bound v h)
  have inj {v w : Fin n} {j l : ℕ} (hj : j ≤ n + 3) (hl : l ≤ n + 3) (he : p v j = p w l) :
      v = w ∧ j = l := by
    have h := congrArg Fin.val he
    rw [val v hj, val w hl] at h
    exact (pos_inj v.isLt w.isLt h).imp Fin.ext id
  have adj {x y : Fin I.1} (h : (Graph I).Adj x y) :
      ∃ v j, j < n + 3 ∧ x = p v (j + 1) ∧ (y = p v j ∨ ∃ w, side A v j w ∧ y = p w 1) := by
    obtain ⟨v, j, hj, hx, hy⟩ := (spec x y).mp h
    refine ⟨v, j, hj, Fin.ext (hx.trans (val v hj).symm), ?_⟩
    rcases hy with h | ⟨w, hs, h⟩
    · exact .inl (Fin.ext (h.trans (val v hj.le).symm))
    · exact .inr ⟨w, hs, Fin.ext (h.trans (val w (by omega)).symm)⟩
  have step (v : Fin n) (j : ℕ) (hj : j < n + 3) (x : Fin I.1) :
      (Graph I).Adj (p v (j + 1)) x ↔ x = p v j ∨ ∃ w, side A v j w ∧ x = p w 1 := by
    constructor
    · intro h
      obtain ⟨w, l, hl, he, hx⟩ := adj h
      obtain ⟨rfl, h⟩ := inj hj hl he
      rwa [Nat.succ.inj h]
    · intro h
      refine (spec _ _).mpr ⟨v, j, hj, val v hj, ?_⟩
      rcases h with rfl | ⟨w, hw, rfl⟩
      · exact .inl (val v hj.le)
      · exact .inr ⟨w, hw, val w (by omega)⟩
  have decreasing {x y : ℕ} (h : (x, y) ∈ I.2.1) : y < x ∧ x < I.1 := by
    obtain ⟨v, j, hj, rfl, hy⟩ := (spec x y).mp h
    refine ⟨?_, bound v hj⟩
    rcases hy with rfl | ⟨w, hw, rfl⟩
    · exact pos_lt v.isLt (Nat.lt_succ_self j)
    · exact pos_lt w.isLt (by unfold side at hw; omega)
  constructor
  · refine ⟨?_, ?_, ?_, ?_, Nat.add_pos_left (Nat.mul_pos hn (by omega)) _⟩
    · change ((List.range n).flatMap (row n A)).Nodup
      rw [List.nodup_flatMap]
      refine ⟨fun v hv => row_nodup A (⟨v, List.mem_range.mp hv⟩ : Fin n), ?_⟩
      apply List.nodup_range.pairwise_of_forall_ne
      rintro a ha b hb hab ⟨x, y⟩ hx hy
      obtain ⟨j, _, h, _⟩ := (row_spec (A := A) ⟨a, List.mem_range.mp ha⟩ x y).mp hx
      obtain ⟨l, _, h', _⟩ := (row_spec (A := A) ⟨b, List.mem_range.mp hb⟩ x y).mp hy
      exact hab (pos_inj (List.mem_range.mp ha) (List.mem_range.mp hb) (h.symm.trans h')).1
    · rintro ⟨x, y⟩ h
      obtain ⟨hlt, hb⟩ := decreasing h
      exact ⟨hb, hlt.trans hb⟩
    · have dec {x y : Fin I.1} (h : Relation.TransGen (Graph I).Adj x y) : y.val < x.val := by
        induction h with
        | single h => exact (decreasing h).1
        | tail _ h ih => exact (decreasing h).1.trans ih
      exact fun v h => (lt_irrefl _ (dec h))
    · intro x
      by_cases h : ∃ y, (Graph I).Adj x y
      · obtain ⟨y, hy⟩ := h
        obtain ⟨v, j, hj, rfl, _⟩ := adj hy
        let w : Fin n := if h : j - 3 < n then ⟨j - 3, h⟩ else v
        let z := if j = 2 then v else w
        have sub : {u | (Graph I).Adj (p v (j + 1)) u} ⊆ {p v j, p z 1} := by
          intro u hu
          rcases (step v j hj u).mp hu with rfl | ⟨a, ha, rfl⟩
          · simp
          have : z = a := by
            rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
            · simp [z]
            · simp [z, w, show a.val + 3 ≠ 2 by omega]
          simp [this]
        exact (Set.ncard_le_ncard sub).trans (by simpa using Set.ncard_insert_le (p v j) {p z 1})
      · push Not at h
        have : {u | (Graph I).Adj x u} = ∅ := Set.eq_empty_of_forall_notMem h
        change {u | (Graph I).Adj x u}.ncard ≤ 2
        simp [this]
  · refine ⟨⟨p, inj, ?_, step, ?_, ?_⟩⟩
    · intro v x h
      obtain ⟨w, j, hj, he, _⟩ := adj h
      have := (inj (by omega) hj he).2
      omega
    · intro v x h
      obtain ⟨w, j, hj, _, he | ⟨a, _, he⟩⟩ := adj h
      · have := (inj le_rfl hj.le he).2
        omega
      · have := (inj le_rfl (by omega) he).2
        omega
    · intro x hx
      by_cases h : ∃ y, (Graph I).Adj x y
      · obtain ⟨y, hy⟩ := h
        obtain ⟨v, j, hj, rfl, _⟩ := adj hy
        by_cases h : j + 1 < n + 3
        · exact False.elim (hx _ ((step v _ h _).mpr (.inl rfl)))
        · exact .inr ⟨v, by rw [show j + 1 = n + 3 by omega]⟩
      · exact .inl (not_exists.mp h)

/-! ### Constructing a program -/

private inductive Program (i : Inst) : ℕ → MachineState i.1 → MachineState i.1 → Prop
  | nil (s) : Program i 0 s s
  | cons {s t u a d} : Step i s a t → Program i d t u → Program i (d + 1) s u

private theorem Program.join {s t u : MachineState i.1} {a b : ℕ}
    (h : Program i a s t) (g : Program i b t u) : Program i (a + b) s u := by
  induction h with
  | nil => simpa using g
  | cons step _ ih => rw [Nat.succ_add]; exact .cons step (ih g)

private theorem Program.trace {s t : MachineState i.1} {a : ℕ} (h : Program i a s t) :
    ∃ p : List (Instruction i.1), p.length = a ∧ ∃ u : ℕ → MachineState i.1,
      u 0 = s ∧ (∀ k (hk : k < p.length), Step i (u k) p[k] (u (k + 1))) ∧ u a = t := by
  induction h with
  | nil s => exact ⟨[], rfl, fun _ => s, rfl, by simp, rfl⟩
  | @cons s t u a d ha _ ih =>
    obtain ⟨p, hp, r, hr, hs, ht⟩ := ih
    refine ⟨a :: p, by simp [hp], fun j => Nat.casesOn j s r, rfl, ?_, ht⟩
    rintro (_ | j) hj
    · exact (show Step i s a (r 0) from hr.symm ▸ ha)
    · exact hs j (Nat.lt_of_succ_lt_succ hj)

private theorem many (S : Finset (Fin n)) (s : MachineState i.1) (d : ℕ)
    (out : Fin n → Set (Fin i.1))
    (each : ∀ v ∈ S, ∀ t : MachineState i.1, s.2 ⊆ t.2 →
      ∃ u, Program i d t u ∧ t.2 ⊆ u.2 ∧ out v ⊆ u.2) :
    ∃ t, Program i (S.card * d) s t ∧ s.2 ⊆ t.2 ∧ ∀ v ∈ S, out v ⊆ t.2 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨s, by simpa using Program.nil (i := i) s, Set.Subset.rfl, by simp⟩
  | @insert v S hv ih =>
    obtain ⟨t, ht, hst, hS⟩ := ih (fun w hw => each w (Finset.mem_insert_of_mem hw))
    obtain ⟨u, hu, htu, hout⟩ := each v (Finset.mem_insert_self _ _) t hst
    rw [Finset.card_insert_of_notMem hv, Nat.succ_mul]
    refine ⟨u, ht.join hu, hst.trans htu, ?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hm
    · exact hout
    · exact (hS _ hm).trans htu

private theorem seed (L : Layout i n A) (v : Fin n) (s : MachineState i.1)
    (h : L.p v 0 ∈ s.2) : Program i 3 s (some (L.p v 1), insert (L.p v 1) s.2) := by
  refine .cons (a := .load (L.p v 0)) ⟨h, rfl⟩ (.cons (a := .op (L.p v 1))
    ⟨_, rfl, (L.step v 0 (by omega) _).mpr (.inl rfl), ?_, rfl⟩
      (.cons (a := .store) ⟨_, rfl, rfl⟩ (.nil _)))
  intro x hx hne
  obtain ⟨w, hw, _⟩ := ((L.step v 0 (by omega) x).mp hx).resolve_left hne
  unfold side at hw
  omega

private theorem finish (L : Layout i n A) (v : Fin n) (M : Set (Fin i.1))
    (hv : L.p v 1 ∈ M) (ha : ∀ w : Fin n, A v w = true → L.p w 1 ∈ M) :
    Program i (n + 3) (some (L.p v 1), M)
      (some (L.p v (n + 3)), insert (L.p v (n + 3)) M) := by
  have go (d : ℕ) (hd : d ≤ n + 2) :
      Program i d (some (L.p v 1), M) (some (L.p v (d + 1)), M) := by
    induction d with
    | zero => exact .nil _
    | succ d ih =>
      refine (ih (by omega)).join (b := 1) (.cons (a := .op (L.p v (d + 2)))
        ⟨_, rfl, (L.step v (d + 1) (by omega) _).mpr (.inl rfl), ?_, rfl⟩ (.nil _))
      intro x hx hne
      obtain ⟨w, hw, rfl⟩ := ((L.step v _ (by omega) x).mp hx).resolve_left hne
      rcases hw with ⟨_, rfl⟩ | ⟨_, h⟩
      · exact hv
      · exact ha _ h
  exact (go _ le_rfl).join (b := 1) (.cons (a := .store) ⟨_, rfl, rfl⟩ (.nil _))

private theorem feasible_of_cover (L : Layout i n A) (S : Finset (Fin n))
    (hc : Covered A S) (hk : n * (n + 6) + S.card ≤ i.2.2) :
    CodeGenerationOnAOneRegisterMachineFeasible i := by
  let s : MachineState i.1 := (none, {x | ∀ y, ¬ (Graph i).Adj x y})
  have leaf (v) : L.p v 0 ∈ s.2 := L.initial v
  obtain ⟨t, ht, hst, hS⟩ := many (i := i) S s 3 (fun v => {L.p v 1}) (by
    intro v _ r hr
    exact ⟨_, seed L v r (hr (leaf v)), Set.subset_insert _ _, Set.singleton_subset_iff.mpr
      (Set.mem_insert _ _)⟩)
  obtain ⟨u, hu, htu, hU⟩ := many (i := i) Sᶜ t (n + 6)
      (fun v => {L.p v 1, L.p v (n + 3)}) (by
    intro v hv r hr
    have need (w : Fin n) (h : A v w = true) : L.p w 1 ∈ insert (L.p v 1) r.2 :=
      Set.mem_insert_of_mem _ (hr (hS w ((hc v w h).resolve_left (Finset.mem_compl.mp hv))
        (Set.mem_singleton _)))
    rw [show n + 6 = 3 + (n + 3) by omega]
    refine ⟨_, (seed L v r (hr (hst (leaf v)))).join (finish L v _ (Set.mem_insert _ _) need),
      (Set.subset_insert _ _).trans (Set.subset_insert _ _), ?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · simp
    · simp [Set.mem_singleton_iff.mp h])
  have known (v : Fin n) : L.p v 1 ∈ u.2 := by
    by_cases hv : v ∈ S
    · exact htu (hS v hv (Set.mem_singleton _))
    · exact hU v (Finset.mem_compl.mpr hv) (by simp)
  obtain ⟨z, hz, huz, hZ⟩ := many (i := i) S u (n + 4) (fun v => {L.p v (n + 3)}) (by
    intro v _ r hr
    exact ⟨_, .cons (a := .load (L.p v 1)) ⟨hr (known v), rfl⟩
      (finish L v _ (hr (known v)) (fun w _ => hr (known w))),
      Set.subset_insert _ _, Set.singleton_subset_iff.mpr (Set.mem_insert _ _)⟩)
  obtain ⟨p, hp, r, hr, hs, hend⟩ := ((ht.join hu).join hz).trace
  refine ⟨p, hp.le.trans (le_trans ?_ hk), fun j => r j, hr, fun j => hs j j.isLt, ?_⟩
  · have hcard : Sᶜ.card + S.card = n := by simp
    conv_rhs => lhs; lhs; rw [← hcard]
    ring_nf
    exact le_rfl
  · intro x hx
    change x ∈ (r p.length).2
    rw [hp, hend]
    rcases L.roots x hx with h | ⟨v, rfl⟩
    · exact huz (htu (hst h))
    by_cases hv : v ∈ S
    · exact hZ _ hv (Set.mem_singleton _)
    · exact huz (hU v (Finset.mem_compl.mpr hv) (by simp))

/-! ### Accounting for instructions by row -/

private structure Trace (i : Inst) where
  len : ℕ
  s : ℕ → MachineState i.1
  init : s 0 = (none, {x | ∀ y, ¬ (Graph i).Adj x y})
  next : ∀ t < len, ∃ a, Step i (s t) a (s (t + 1))

namespace Trace

variable (T : Trace i) (L : Layout i n A)

private def reg (t : ℕ) (v : Fin n) (j : ℕ) := (T.s t).1 = some (L.p v j)
private def mem (t : ℕ) (v : Fin n) (j : ℕ) := L.p v j ∈ (T.s t).2

-- `cost t v` counts the instructions so far whose output register belongs to row v.
-- `fresh t v` says that every other row started by time t started strictly before v.
open Classical in
private noncomputable def cost : ℕ → Fin n → ℕ
  | 0, _ => 0
  | t + 1, v => cost t v + if ∃ j ≤ n + 3, T.reg L (t + 1) v j then 1 else 0

private def earlier (w v : Fin n) := ∃ t, 0 < T.cost L t w ∧ T.cost L t v = 0
private def fresh (t : ℕ) (v : Fin n) :=
  ∀ w, w ≠ v → 0 < T.cost L t w → T.earlier L w v

variable {T L} {v w : Fin n} {t j : ℕ}

private theorem mono (T : Trace i) (L : Layout i n A) (v : Fin n) :
    Monotone (fun t => T.cost L t v) :=
  monotone_nat_of_le_succ (by intro t; rw [cost]; exact Nat.le_add_right ..)

private theorem charge (h : T.reg L (t + 1) v j) (hj : j ≤ n + 3) :
    T.cost L (t + 1) v = T.cost L t v + 1 := by
  rw [cost, ite_eq_left ⟨j, hj, h⟩]

private theorem other (h : T.reg L (t + 1) v j) (hj : j ≤ n + 3) (hne : w ≠ v) :
    T.cost L (t + 1) w = T.cost L t w := by
  rw [cost, ite_eq_right, Nat.add_zero]
  rintro ⟨l, hl, he⟩
  exact hne (L.inj hl hj (Option.some.inj (he.symm.trans h))).1

private theorem total (T : Trace i) (L : Layout i n A) (t : ℕ) :
    ∑ v, T.cost L t v ≤ t := by
  induction t with
  | zero => simp [cost]
  | succ t ih =>
    by_cases h : ∃ v j, j ≤ n + 3 ∧ T.reg L (t + 1) v j
    · obtain ⟨v, j, hj, hr⟩ := h
      have e (w : Fin n) : T.cost L (t + 1) w = T.cost L t w + if v = w then 1 else 0 := by
        by_cases hw : w = v
        · subst w; simp [charge hr hj]
        · simp [other hr hj hw, Ne.symm hw]
      simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      omega
    · have e (w : Fin n) : T.cost L (t + 1) w = T.cost L t w := by
        rw [cost, ite_eq_right (fun ⟨j, hj, hr⟩ => h ⟨w, j, hj, hr⟩), Nat.add_zero]
      simp only [e]
      omega

private theorem advance (h : T.reg L (t + 1) v j) (hj : j ≤ n + 3)
    (hf : T.fresh L t v) : T.fresh L (t + 1) v := by
  intro w hw hc
  rw [other h hj hw] at hc
  exact hf w hw hc

private theorem stored (ht : t ≤ T.len) (hj : j < n + 3) (hm : T.mem L t v (j + 1)) :
    ∃ b < t, T.reg L b v (j + 1) ∧ T.reg L (b + 1) v (j + 1) ∧
      T.cost L b v < T.cost L t v := by
  induction t with
  | zero =>
    unfold mem at hm
    rw [T.init] at hm
    exact False.elim (hm _ ((L.step v j hj _).mpr (.inl rfl)))
  | succ t ih =>
    by_cases h : T.mem L t v (j + 1)
    · obtain ⟨b, hb, hr, hr', hc⟩ := ih (by omega) h
      exact ⟨b, by omega, hr, hr', hc.trans_le (T.mono L v (Nat.le_succ t))⟩
    have hs : T.reg L t v (j + 1) ∧ T.reg L (t + 1) v (j + 1) := by
      obtain ⟨a, ha⟩ := T.next t ht
      unfold mem at hm h
      unfold reg
      cases a with
      | load x => exact False.elim (h (by rw [ha.2] at hm; exact hm))
      | op x =>
        obtain ⟨_, _, _, _, e⟩ := ha
        rw [e] at hm
        exact False.elim (h hm)
      | store =>
        obtain ⟨u, hr, e⟩ := ha
        rw [e] at hm ⊢
        have he := (Set.mem_insert_iff.mp hm).resolve_right h
        exact ⟨hr.trans (congrArg some he.symm), congrArg some he.symm⟩
    exact ⟨t, Nat.lt_succ_self _, hs.1, hs.2, by rw [charge hs.2 hj]; omega⟩

private theorem prev (ht : t < T.len) (hj : j < n + 3) (hr : T.reg L (t + 1) v (j + 1)) :
    T.mem L t v (j + 1) ∨ T.reg L t v (j + 1) ∨
    (T.reg L t v j ∧ ∀ w, side A v j w → T.mem L t w 1) ∨
    (T.mem L t v j ∧ ∃ w, side A v j w ∧ T.reg L t w 1) := by
  obtain ⟨a, ha⟩ := T.next t ht
  unfold reg at hr ⊢
  cases a with
  | load x =>
    obtain ⟨hm, e⟩ := ha
    rw [e] at hr
    exact .inl ((Option.some.inj hr) ▸ hm : L.p v (j + 1) ∈ (T.s t).2)
  | store =>
    obtain ⟨u, h, e⟩ := ha
    rw [e] at hr
    exact .inr (.inl (h.trans hr))
  | op x =>
    obtain ⟨u, h, hadj, hm, e⟩ := ha
    rw [e] at hr
    obtain rfl := Option.some.inj hr
    have ne (w : Fin n) (hw : side A v j w) : L.p w 1 ≠ L.p v j := by
      intro he
      have := (L.inj (by omega) hj.le he).2
      unfold side at hw
      omega
    right; right
    rcases (L.step v _ hj u).mp hadj with rfl | ⟨w, hw, rfl⟩
    · exact .inl ⟨h, fun w hw => hm _ ((L.step v j hj _).mpr (.inr ⟨w, hw, rfl⟩)) (ne w hw)⟩
    · exact .inr ⟨hm _ ((L.step v j hj _).mpr (.inl rfl)) (ne w hw).symm, w, hw, h⟩

private theorem first (ht : t ≤ T.len) (hj : j ≤ 2) (hr : T.reg L t v j) :
    j + 1 ≤ T.cost L t v ∧ (T.cost L t v = j + 1 → T.fresh L t v) := by
  induction t using Nat.strong_induction_on generalizing j with
  | ind t ih =>
    cases t with
    | zero => simp [reg, T.init] at hr
    | succ t =>
      rw [charge hr (by omega)]
      cases j with
      | zero =>
        refine ⟨by omega, fun h => advance hr (by omega) ?_⟩
        exact fun _ _ hw => ⟨t, hw, by omega⟩
      | succ j =>
        rcases prev ht (by omega) hr with hm | h | ⟨h, _⟩ | ⟨_, w, hw, _⟩
        · obtain ⟨b, hb, h, _, hc⟩ := stored (by omega) (by omega) hm
          have := (ih b (by omega) (by omega) hj h).1
          exact ⟨by omega, by omega⟩
        · have := (ih t (by omega) (by omega) hj h).1
          exact ⟨by omega, by omega⟩
        · obtain ⟨hc, hf⟩ := ih t (by omega) (by omega) (by omega) h
          exact ⟨by omega, fun e => advance hr (by omega) (hf (by omega))⟩
        · unfold side at hw
          omega

private theorem mem_small (ht : t ≤ T.len) (hj : j < 2) (hm : T.mem L t v (j + 1)) :
    j + 3 ≤ T.cost L t v := by
  obtain ⟨b, hb, h, _, hc⟩ := stored ht (by omega) hm
  have := (first (by omega) (by omega) h).1
  omega

private theorem before {l : ℕ} (ht : t < T.len) (hj : j ≤ n + 3) (hl : l ≤ n + 3)
    (hne : j ≠ l) (hr : T.reg L (t + 1) v j) (hm : T.mem L (t + 1) v l) : T.mem L t v l := by
  obtain ⟨a, ha⟩ := T.next t ht
  unfold mem at hm ⊢
  cases a with
  | load x => rw [ha.2] at hm; exact hm
  | op x => obtain ⟨_, _, _, _, e⟩ := ha; rw [e] at hm; exact hm
  | store =>
    obtain ⟨u, _, e⟩ := ha
    unfold reg at hr
    rw [e] at hr hm
    exact (Set.mem_insert_iff.mp hm).resolve_left fun h =>
      hne (L.inj hj hl ((Option.some.inj hr).symm.trans h.symm)).2

private theorem both (ht : t ≤ T.len) (h₁ : T.mem L t v 1) (hr : T.reg L t v 2) :
    4 ≤ T.cost L t v ∧ (T.cost L t v = 4 → T.fresh L t v) := by
  cases t with
  | zero => simp [reg, T.init] at hr
  | succ t =>
    rw [charge hr (by omega)]
    have h₀ := before ht (by omega) (by omega) (by decide) hr h₁
    have hc := mem_small (by omega) (by decide) h₀
    refine ⟨by omega, fun h => advance hr (by omega) ?_⟩
    have hreg : ∃ l ≤ 2, T.reg L t v l := by
      rcases prev ht (by omega) hr with hm | h' | ⟨h', _⟩ | ⟨_, w, hw, _⟩
      · have := mem_small (by omega) (by decide) hm
        omega
      · exact ⟨_, le_rfl, h'⟩
      · exact ⟨1, by decide, h'⟩
      · unfold side at hw
        omega
    obtain ⟨l, hl, h'⟩ := hreg
    obtain ⟨b, hb, h₁', he, hc'⟩ := stored (by omega) (by omega) h₀
    obtain ⟨hcost, hfresh⟩ := first (by omega) (by decide) h₁'
    have hb' : b + 1 = t := by
      cases t with
      | zero => omega
      | succ a =>
        by_contra hn
        have hm : T.cost L (b + 1) v ≤ T.cost L a v := T.mono L v (show b + 1 ≤ a by omega)
        rw [charge he (by omega)] at hm
        rw [charge h' (by omega)] at h
        omega
    rw [← hb']
    exact advance he (by omega) (hfresh (by omega))

private theorem high (ht : t ≤ T.len) (hj : j ≤ n) (hr : T.reg L t v (j + 3)) :
    j + 5 ≤ T.cost L t v ∧ (T.cost L t v = j + 5 → T.fresh L t v ∧
      ∀ w : Fin n, w.val < j → A v w = true → w ≠ v → T.earlier L w v) := by
  induction t using Nat.strong_induction_on generalizing j with
  | ind t ih =>
    cases t with
    | zero => simp [reg, T.init] at hr
    | succ t =>
      rw [charge hr (by omega)]
      rcases prev ht (by omega) hr with hm | h | ⟨h, hs⟩ | ⟨hm, w, hw, h⟩
      · obtain ⟨b, hb, h, _, hc⟩ := stored (by omega) (by omega) hm
        have := (ih b (by omega) (by omega) hj h).1
        exact ⟨by omega, by omega⟩
      · have := (ih t (by omega) (by omega) hj h).1
        exact ⟨by omega, by omega⟩
      · cases j with
        | zero =>
          obtain ⟨hc, hf⟩ := both (by omega) (hs v (.inl ⟨rfl, rfl⟩)) h
          exact ⟨by omega, fun e => ⟨advance hr (by omega) (hf (by omega)), by simp⟩⟩
        | succ j =>
          obtain ⟨hc, hf⟩ := ih t (by omega) (by omega) (show j ≤ n by omega) h
          refine ⟨by omega, fun e => ?_⟩
          obtain ⟨hf, he⟩ := hf (by omega)
          refine ⟨advance hr (by omega) hf, ?_⟩
          intro w hw ha hne
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hw) with hlt | heq
          · exact he w hlt ha hne
          · have := mem_small (by omega) (by decide) (hs w (.inr ⟨by omega, ha⟩))
            exact hf w hne (by omega)
      · cases j with
        | zero =>
          have he : w = v := by
            rcases hw with ⟨_, he⟩ | ⟨he, _⟩
            · exact he
            · omega
          subst w
          cases t with
          | zero => simp [reg, T.init] at h
          | succ a =>
            have hm' := before (by omega) (by omega) (by omega) (by decide) h hm
            have := mem_small (by omega) (by decide) hm'
            rw [charge h (by omega)]
            exact ⟨by omega, by omega⟩
        | succ j =>
          obtain ⟨b, hb, h', _, hc⟩ := stored (by omega) (by omega) hm
          have := (ih b (by omega) (by omega) (show j ≤ n by omega) h').1
          exact ⟨by omega, by omega⟩

private theorem asymm (h : T.earlier L v w) (g : T.earlier L w v) : False := by
  obtain ⟨a, ha, hz⟩ := h
  obtain ⟨b, hb, he⟩ := g
  rcases le_total a b with h | h
  · exact (ha.trans_le (T.mono L v h)).ne he.symm
  · exact (hb.trans_le (T.mono L w h)).ne hz.symm

end Trace

private theorem cover_of_feasible (L : Layout i n A) (hs : ∀ v w, A v w = A w v)
    (hl : ∀ v, A v v = false) (hk : i.2.2 = n * (n + 6) + k)
    (h : CodeGenerationOnAOneRegisterMachineFeasible i) :
    ∃ S : Finset (Fin n), S.card ≤ k ∧ Covered A S := by
  classical
  obtain ⟨p, hp, s, hi, hstep, hroot⟩ := h
  let r (j : ℕ) := if hj : j ≤ p.length then s ⟨j, Nat.lt_succ_of_le hj⟩ else s 0
  have hrun (t : ℕ) (ht : t < p.length) : ∃ a, Step i (r t) a (r (t + 1)) :=
    ⟨p[t], by simpa [r, ht, ht.le] using hstep ⟨t, ht⟩⟩
  let T : Trace i := ⟨p.length, r, by simpa [r] using hi, hrun⟩
  let c := T.cost L T.len
  let S := Finset.univ.filter fun v => n + 6 < c v
  have per (v : Fin n) : n + 6 ≤ c v ∧ (v ∉ S → ∀ w : Fin n, A v w = true → T.earlier L w v) := by
    have hm : T.mem L T.len v (n + 3) := by
      simpa [Trace.mem, T, r, Fin.last] using hroot _ (L.final v)
    obtain ⟨b, hb, h, _, hc⟩ := Trace.stored le_rfl (by omega) hm
    obtain ⟨hmin, hf⟩ := Trace.high hb.le le_rfl h
    change T.cost L b v < c v at hc
    refine ⟨by omega, ?_⟩
    intro hv w ha
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
    exact (hf (by omega)).2 w w.isLt ha (fun he => by rw [he, hl] at ha; contradiction)
  refine ⟨S, ?_, ?_⟩
  · have small : (∑ v : Fin n, ((n + 6) + if v ∈ S then 1 else 0)) ≤ ∑ v, c v := by
      apply Finset.sum_le_sum
      intro v _
      split
      · rename_i hv
        exact (Finset.mem_filter.mp hv).2
      · exact (per v).1
    have h := small.trans ((T.total L T.len).trans hp)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter, hk] at h
    exact Nat.le_of_add_le_add_left h
  · intro v w ha
    by_contra! h
    exact Trace.asymm ((per v).2 h.1 w ha) ((per w).2 h.2 v ((hs v w).symm.trans ha))

private def incident (key e : Bits) : Bool :=
  let u := decodeNat (firstFrame key)
  let v := decodeNat (afterFrame key)
  let a := decodeNat (firstFrame e)
  let b := decodeNat (afterFrame e)
  (decide (u = a) && decide (v = b)) || (decide (u = b) && decide (v = a))

private def matrix (es : Bits) (v w : ℕ) : Bool :=
  anyF incident (delimit (encodeNat v) ++ encodeNat w) es

private def convertVC (x : Bits) : Bits :=
  let y := cliqueToDensest x
  let es := firstFrame (afterFrame y)
  let ks := firstFrame (afterFrame (afterFrame y))
  if y.isEmpty then [] else if decide (decodeNat (firstFrame y) < decodeNat ks) then []
  else bitEncode (target (x.length + 1) (decodeNat ks) (matrix es))

private abbrev NumField (f : Bits → ℕ) := IsPolyTime fun s => encodeNat (f s)

private theorem NumField.add {f g : Bits → ℕ} (hf : NumField f) (hg : NumField g) :
    NumField fun s => f s + g s := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem NumField.mul {f g : Bits → ℕ} (hf : NumField f) (hg : NumField g) :
    NumField fun s => f s * g s := by
  simpa only [decode_encodeNat] using polyEncodeMul hf hg

private theorem num (a : ℕ) : NumField fun _ => a := polyConst _

private theorem size {f : Bits → Bits} (hf : IsPolyTime f) : NumField fun s => (f s).length := by
  have h := (hf.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  simpa only [Function.comp_def, show ∀ x, firstFrame (delimit x) = x from
    fun x => by simpa using firstFrame_delimit x []] using h

private theorem numPos {m v j : Bits → ℕ} (hm : NumField m) (hv : NumField v) (hj : NumField j) :
    NumField fun s => pos (m s) (v s) (j s) := (hj.mul hm).add hv

private def arc (a b : ℕ) := delimit (delimit (encodeNat a) ++ encodeNat b)

private theorem polyArc {a b : Bits → ℕ} (ha : NumField a) (hb : NumField b) :
    IsPolyTime fun s => arc (a s) (b s) := (polyPack ha hb).comp polyDelimit

private theorem polyMatrix {e : Bits → Bits} {a b : Bits → ℕ} (he : IsPolyTime e)
    (ha : NumField a) (hb : NumField b) : IsPolyTime fun s => matrix (e s) (a s) (b s) := by
  refine polyAnyF (P := incident) ?_ (polyPack ha hb) he
  have u := polyFirstFrame.comp polyFirstFrame
  have v := polyFirstFrame.comp polyAfterFrame
  have x := polyAfterFrame.comp polyFirstFrame
  have y := polyAfterFrame.comp polyAfterFrame
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and (polyNatEq u x) (polyNatEq v y))
    (IsPolyTime.combine Bool.and (polyNatEq u y) (polyNatEq v x))

private theorem zeros {f : Bits → Bits} (hf : IsPolyTime f) (a : ℕ) :
    IsPolyTime fun s => List.replicate ((f s).length + a) false := by
  simpa only [Function.comp_def, Polynomial.eval_X, List.length_append, List.length_replicate] using
    (polyAppend hf (polyConst (List.replicate a false))).comp (polySize Polynomial.X)

private theorem polyRow {x e : Bits → Bits} {v : Bits → ℕ}
    (hx : IsPolyTime x) (he : IsPolyTime e) (hv : NumField v) :
    IsPolyTime fun s => bitEncode (row ((x s).length + 1) (matrix (e s)) (v s)) := by
  let m := fun s => (x s).length + 1
  let body (s : Bits) (j : ℕ) := arc (pos (m s) (v s) (j + 1)) (pos (m s) (v s) j)
  let extra (s : Bits) (w : ℕ) := if matrix (e s) (v s) w then
    arc (pos (m s) (v s) (w + 4)) (pos (m s) w 1) else []
  have hm : NumField m := (size hx).add (num 1)
  have hm' : NumField (fun s => m (afterFrame s)) := (size (polyAfterFrame.comp hx)).add (num 1)
  have hv' : NumField (fun s => v (afterFrame s)) := polyAfterFrame.comp hv
  have hi := size polyFirstFrame
  have h₁ := polyFlatMapRange (n := fun s => m s + 3) (f := body) (zeros hx 4)
    (polyArc (numPos hm' hv' (hi.add (num 1))) (numPos hm' hv' hi))
  have h₂ := polyFlatMapRange (n := m) (f := extra) (zeros hx 1)
    (polyIte (polyMatrix (polyAfterFrame.comp he) hv' hi)
      (polyArc (numPos hm' hv' (hi.add (num 4))) (numPos hm' hi (num 1))) (polyConst []))
  have h₃ := polyArc (numPos hm hv (num 3)) (numPos hm hv (num 1))
  convert polyAppend h₁ (polyAppend h₃ h₂) using 2 with s
  rw [bitEncode_eq_flatMap, row, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
    List.flatMap_assoc]
  congr 2
  apply List.flatMap_congr
  intro w _
  unfold extra m
  split
  · exact List.append_nil _
  · rfl

private theorem poly_convertVC : IsPolyTime convertVC := by
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  have hy := isPolyTime_cliqueToDensest
  have he := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hks := ((hy.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  let e (s : Bits) := firstFrame (afterFrame (cliqueToDensest s))
  let ks (s : Bits) := firstFrame (afterFrame (afterFrame (cliqueToDensest s)))
  have hk : NumField fun s => decodeNat (ks s) := by
    simpa only [NumField, ks, Function.comp_def, decode_encodeNat, Nat.add_zero] using
      polyEncodeAdd hks (polyConst (encodeNat 0))
  have hn : NumField fun s => s.length + 1 := (size hid).add (num 1)
  have harcs := polyFlatMapRange (n := fun s => s.length + 1)
    (f := fun s v => bitEncode (row (s.length + 1) (matrix (e s)) v)) (zeros hid 1)
    (polyRow polyAfterFrame (polyAfterFrame.comp he) (size polyFirstFrame))
  have hlist : IsPolyTime fun s : Bits =>
      bitEncode ((List.range (s.length + 1)).flatMap (row (s.length + 1) (matrix (e s)))) := by
    convert harcs using 2 with s
    rw [bitEncode_eq_flatMap, List.flatMap_assoc]
    exact List.flatMap_congr fun v _ => (bitEncode_eq_flatMap _).symm
  exact polyIte (hy.comp polyIsEmpty) (polyConst [])
    (polyIte (polyNatLt (hy.comp polyFirstFrame) hks) (polyConst [])
      (polyPack (((hn.add (num 4)).mul hn).add (num 1))
        (polyPack hlist ((hn.mul (hn.add (num 6))).add hk))))

private theorem matrix_iff (es : Arcs) (v w : ℕ) :
    matrix (bitEncode es) v w = true ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
  let Q (e : ℕ × ℕ) := decide ((v, w) = e ∨ (w, v) = e)
  have correct (b : Bits) (e : ℕ × ℕ) (h : bitDecode b = some e) :
      incident (delimit (encodeNat v) ++ encodeNat w) b = Q e := by
    obtain ⟨a, c⟩ := e
    obtain ⟨ha, hc⟩ := decode_pair_fields h
    have ea : decodeNat (firstFrame b) = a := Option.some.inj ha
    have ec : decodeNat (afterFrame b) = c := Option.some.inj hc
    simp [incident, Q, ea, ec, and_comm]
  rw [matrix, anyF_decode (bitDecode_bitEncode es) correct, List.any_eq_true]
  simp only [Q, decide_eq_true_eq]
  grind

private theorem accept_target {bits : Bits} (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) {N : ℕ} (hn : n < N) :
    vertexCoverDec (encodeKG k n bits) = codeGenerationOnAOneRegisterMachineDec
      (bitEncode (target N k (matrix (bitEncode (edgesOfBits n bits))))) := by
  classical
  let es := edgesOfBits n bits
  let A := matrix (bitEncode es)
  let f : Fin n → Fin N := Fin.castLE hn.le
  have hf : Function.Injective f := fun _ _ h => Fin.ext (congrArg (Fin.val (n := N)) h)
  have sym (a b : ℕ) : A a b = A b a := by
    rw [Bool.eq_iff_iff, matrix_iff, matrix_iff, or_comm]
  have loop (a : ℕ) : A a a = false := by
    rw [Bool.eq_false_iff, ne_eq, matrix_iff, or_self]
    intro h
    exact (lt_irrefl a) (edge_increasing h).1
  obtain ⟨hw, ⟨L⟩⟩ := layout_target (Nat.zero_lt_of_lt hn) k A
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb,
    codeGenerationOnAOneRegisterMachineDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, hc⟩
    refine ⟨hw, feasible_of_cover L (s.image f) ?_
      (Nat.add_le_add_left (Finset.card_image_le.trans hs.le) _)⟩
    have hit (a b : Fin N) (he : (a.val, b.val) ∈ es) : a ∈ s.image f ∨ b ∈ s.image f := by
      obtain ⟨ha, hb'⟩ := edge_increasing he
      let u : Fin n := ⟨a, ha.trans hb'⟩
      let v : Fin n := ⟨b, hb'⟩
      have hadj : (toGraph n bits).Adj u v :=
        ⟨fun h => ha.ne (congrArg (Fin.val (n := n)) h), (mem_edges hb ha hb').mp he⟩
      exact (hc hadj).imp (fun h => Finset.mem_image.mpr ⟨u, h, Fin.ext rfl⟩)
        (fun h => Finset.mem_image.mpr ⟨v, h, Fin.ext rfl⟩)
    intro a b ha
    rcases (matrix_iff _ _ _).mp ha with h | h
    · exact hit a b h
    · exact (hit b a h).symm
  · rintro ⟨_, h⟩
    obtain ⟨S, hsize, hc⟩ := cover_of_feasible (k := k) L sym loop rfl h
    let s := S.preimage f hf.injOn
    have hsmall : s.card ≤ k := by
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hsize
    obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hsmall
      (by simpa using hk)
    refine ⟨t, ht, ?_⟩
    have hit (a b : Fin n) (hab : (toGraph n bits).Adj a b) (hlt : a.val < b.val) :
        a ∈ t ∨ b ∈ t := by
      have he : A (f a) (f b) = true :=
        (matrix_iff _ _ _).mpr (.inl ((mem_edges hb hlt b.isLt).mpr hab.2))
      exact (hc _ _ he).imp (fun h => hst (Finset.mem_preimage.mpr h))
        (fun h => hst (Finset.mem_preimage.mpr h))
    intro a b hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab.ne) with h | h
    · exact hit a b hab h
    · exact (hit b a hab.symm h).symm

private theorem convertVC_correct (x : Bits) :
    vertexCoverDec x = codeGenerationOnAOneRegisterMachineDec (convertVC x) := by
  have reject (he : cliqueToDensest x = []) :
      codeGenerationOnAOneRegisterMachineDec (convertVC x) = false := by
    rw [show convertVC x = [] by simp [convertVC, he]]
    rfl
  cases hx : decodeKG x with
  | none =>
    rw [reject (by simp [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some z =>
    obtain ⟨k, n, bits⟩ := z
    by_cases hb : bits.length = (pairs n).length
    · obtain rfl := decodeKG_eq_some_iff.mp hx
      have fields : bitEncode (n, edgesOfBits n bits, k, k.choose 2) =
          delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
            (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := rfl
      have nonempty (a b : Bits) : (delimit a ++ b).isEmpty = false := by cases a <;> rfl
      simp only [convertVC, cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte, fields,
        nonempty, Bool.false_eq_true, firstFrame_delimit, afterFrame_delimit,
        decode_encodeNat, decide_eq_true_eq]
      by_cases hk : n < k
      · rw [ite_eq_left hk, show codeGenerationOnAOneRegisterMachineDec [] = false from rfl,
          Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
        rintro ⟨_, s, hs, _⟩
        exact hk.not_ge (by simpa [hs] using Finset.card_le_univ s)
      · rw [ite_eq_right hk]
        exact accept_target hb (Nat.le_of_not_gt hk) (by simp [encodeKG]; omega)
    · rw [reject (by simp [cliqueToDensest, hx, hb])]
      obtain rfl := decodeKG_eq_some_iff.mp hx
      rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
      exact fun h => hb h.1

/-- **SAT reduces to CODE GENERATION ON A ONE-REGISTER MACHINE.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [PO4]; Bruno and Sethi (1976). -/
public theorem satDec_polyManyOneRed_codeGenerationOnAOneRegisterMachine :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec codeGenerationOnAOneRegisterMachineDec :=
  (vertexCoverDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨convertVC, poly_convertVC, convertVC_correct⟩

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachine
