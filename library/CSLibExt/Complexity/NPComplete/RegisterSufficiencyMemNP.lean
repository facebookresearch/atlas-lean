/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.RegisterSufficiencyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import Mathlib.Data.Fintype.Sort

/-!
# REGISTER SUFFICIENCY belongs to NP

The binary vertex count can be exponentially larger than the input. Give timestamps only for
arc endpoints. At each timestamp give a list covering the just-computed vertex, earlier outputs
and operands still needed later. Isolated vertices can be computed last. To bound this last
phase, certify enough distinct operands that at most `K` vertices are outputs.

A separate list of small indices lets the verifier compare pairs of entries in a list by value,
even for noncanonical encodings, to rule out duplicate arcs and duplicate counted operands.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DecodedInputTests
open MaximumWeightConnectedSubgraph (length_encode_list_le size_decodeNat_le)

section
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

section
omit [BitstringEncoding B]

-- The same auxiliary list of indices serves both distinctness checks. It need not itself
-- be duplicate-free: closure under successor guarantees that no relevant index is missing.
private def Distinct (I : List ℕ) (l : List B) (b : B) : Prop :=
  0 ∈ I ∧ (∀ i ∈ I, i < l.length → ∃ j ∈ I, i + 1 = j) ∧
    ∀ i ∈ I, ∀ j ∈ I, i < l.length → j < l.length → l.getD i b = l.getD j b → i = j

private theorem Distinct.nodup {I : List ℕ} {l : List B} {b : B} (h : Distinct I l b) :
    l.Nodup := by
  have cover : ∀ i ≤ l.length, i ∈ I := by
    intro i hi
    induction i with
    | zero => exact h.1
    | succ i ih =>
      obtain ⟨j, hj, rfl⟩ := h.2.1 i (ih (by omega)) hi
      exact hj
  apply List.nodup_iff_injective_getElem.mpr
  intro i j hij
  apply Fin.ext
  apply h.2.2 i (cover i i.isLt.le) j (cover j j.isLt.le) i.isLt j.isLt
  simpa only [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] using hij

private theorem distinct_range {l : List B} (h : l.Nodup) (b : B) {m : ℕ} (hm : l.length ≤ m) :
    Distinct (List.range (m + 1)) l b := by
  refine ⟨by simp, fun i _ hi => ⟨i + 1, List.mem_range.mpr (by omega), rfl⟩,
    fun i _ j _ hi hj he => ?_⟩
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at he
  exact congrArg Fin.val (List.nodup_iff_injective_getElem.mp h (a₁ := ⟨i, hi⟩)
    (a₂ := ⟨j, hj⟩) he)

end

private theorem testDistinct {u : A → List ℕ} {l : A → List B} (hu : Reads u) (hl : Reads l)
    (b : B) (eqTest : ∀ {f g : (A × ℕ) × ℕ → B}, Reads f → Reads g → Checks fun a => f a = g a) :
    Checks fun a => Distinct (u a) (l a) b := by
  have i := (Reads.self (α := A × ℕ)).snd
  have j := (Reads.self (α := (A × ℕ) × ℕ)).snd
  apply Checks.and (Checks.mem (Reads.const 0) hu)
  apply Checks.and
  · apply Checks.all hu
    apply Checks.imp (Decoded.Reads.ltLen i hl.lift)
    apply Checks.any hu.lift
    exact Checks.eq (Decoded.Reads.add i.lift (Reads.const 1)) j
  · apply Checks.all hu
    apply Checks.all hu.lift
    apply Checks.imp (Decoded.Reads.ltLen i.lift hl.lift.lift)
    apply Checks.imp (Decoded.Reads.ltLen j hl.lift.lift)
    exact (eqTest (Decoded.Reads.getD hl.lift.lift i.lift b)
      (Decoded.Reads.getD hl.lift.lift j b)).imp (Checks.eq i.lift j)

end

/-! ### The certificate and the tests -/

-- (indices, distinct operands D, |D|, n - |D|, rows). The two numbers let us check the
-- final bound by testing binary addition and comparing a binary number with a list length.
private abbrev Cert := List ℕ × List ℕ × ℕ × ℕ × List (ℕ × ℕ × List ℕ)
private abbrev Input := RegisterSufficiencyInstance × Cert

private def Operand (E : List (ℕ × ℕ)) (v : ℕ) := ∃ e ∈ E, e.2 = v

private def Covers (R : List (ℕ × ℕ × List ℕ)) (v : ℕ) := ∃ r ∈ R, r.1 = v

-- Read a row as (vertex, time, registers). A register list may overestimate the live set.
private def RowsOK (i : RegisterSufficiencyInstance) (R : List (ℕ × ℕ × List ℕ)) : Prop :=
  ∀ r ∈ R, r.2.1 < i.1 ∧ ¬(i.2.2 < r.2.2.length) ∧ r.1 ∈ r.2.2 ∧
    ∀ s ∈ R, (s.2.1 = r.2.1 → s.1 = r.1) ∧ ((r.1, s.1) ∈ i.2.1 → s.2.1 < r.2.1) ∧
      (s.2.1 ≤ r.2.1 → (¬ Operand i.2.1 s.1 → s.1 ∈ r.2.2) ∧
        ∀ q ∈ R, r.2.1 < q.2.1 → (q.1, s.1) ∈ i.2.1 → s.1 ∈ r.2.2)

private def Accept (i : RegisterSufficiencyInstance) (c : Cert) : Prop :=
  let (I, D, m, y, R) := c
  0 < i.2.2 ∧ Distinct I i.2.1 (0, 0) ∧ Distinct I D 0 ∧
    D.length = m ∧ m + y = i.1 ∧ y ≤ i.2.2 ∧ (∀ u ∈ D, Operand i.2.1 u) ∧
    (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ Covers R e.1 ∧ Covers R e.2) ∧ RowsOK i R

private theorem testOperand {A : Type} [BitstringEncoding A] {E : A → List (ℕ × ℕ)}
    {f : A → ℕ} (h : Reads E) (k : Reads f) : Checks fun a => Operand (E a) (f a) :=
  Checks.any h (Checks.eq Reads.self.snd.snd k.lift)

private theorem testCovers {A : Type} [BitstringEncoding A] {R : A → List (ℕ × ℕ × List ℕ)}
    {f : A → ℕ} (h : Reads R) (k : Reads f) : Checks fun a => Covers (R a) (f a) :=
  Checks.any h (Checks.eq Reads.self.snd.fst k.lift)

private theorem testRows : Checks fun a : Input => RowsOK a.1 a.2.2.2.2.2 := by
  have x := Reads.self (α := Input)
  have R := x.snd.snd.snd.snd.snd
  have r := (Reads.self (α := Input × (ℕ × ℕ × List ℕ))).snd
  have s := (Reads.self (α := (Input × (ℕ × ℕ × List ℕ)) × (ℕ × ℕ × List ℕ))).snd
  have E := x.fst.snd.fst
  apply Checks.all R
  apply Checks.and (Checks.lt r.snd.fst x.fst.fst.lift)
  apply Checks.and
  · simpa only [not_lt] using Checks.lengthLe r.snd.snd x.fst.snd.snd.lift
  apply Checks.and (Checks.mem r.fst r.snd.snd)
  apply Checks.all R.lift
  apply Checks.and ((Checks.eq s.snd.fst r.snd.fst.lift).imp (Checks.eq s.fst r.fst.lift))
  apply Checks.and ((Checks.edge E.lift.lift r.fst.lift s.fst).imp
    (Checks.lt s.snd.fst r.snd.fst.lift))
  apply Checks.imp (Decoded.Reads.le s.snd.fst r.snd.fst.lift)
  apply Checks.and ((testOperand E.lift.lift s.fst).not.imp (Checks.mem s.fst r.snd.snd.lift))
  apply Checks.all R.lift.lift
  apply Checks.imp (Checks.lt r.snd.fst.lift.lift Reads.self.snd.snd.fst)
  exact (Checks.edge E.lift.lift.lift Reads.self.snd.fst s.fst.lift).imp
    (Checks.mem s.fst.lift r.snd.snd.lift.lift)

private theorem testAccept : Checks fun a : Input => Accept a.1 a.2 := by
  have x := Reads.self (α := Input)
  have E := x.fst.snd.fst
  have I := x.snd.fst
  have D := x.snd.snd.fst
  have m := x.snd.snd.snd.fst
  have y := x.snd.snd.snd.snd.fst
  have R := x.snd.snd.snd.snd.snd
  apply Checks.and (Checks.lt (Reads.const 0) x.fst.snd.snd)
  refine Checks.and (testDistinct I E (0, 0) ?_) ?_
  · intro f g hf hg
    simpa only [Prod.ext_iff] using (Checks.eq hf.fst hg.fst).and (Checks.eq hf.snd hg.snd)
  apply Checks.and (testDistinct I D 0 Checks.eq)
  apply Checks.and (Checks.lengthEq D m)
  apply Checks.and (Checks.eq (Decoded.Reads.add m y) x.fst.fst)
  apply Checks.and (Decoded.Reads.le y x.fst.snd.snd)
  apply Checks.and (Checks.all D (testOperand E.lift Reads.self.snd))
  refine Checks.and ?_ testRows
  apply Checks.all E
  apply Checks.and (Checks.lt Reads.self.snd.fst x.fst.fst.lift)
  apply Checks.and (Checks.lt Reads.self.snd.snd x.fst.fst.lift)
  exact (testCovers R.lift Reads.self.snd.fst).and (testCovers R.lift Reads.self.snd.snd)

/-! ### Active vertices and computation order -/

section
variable {n : ℕ} {E : List (ℕ × ℕ)} {K : ℕ}

private def operands (n : ℕ) (E : List (ℕ × ℕ)) : Finset (Fin n) :=
  Finset.univ.filter fun u => u.val ∈ E.map Prod.snd

private def active (n : ℕ) (E : List (ℕ × ℕ)) : Finset (Fin n) :=
  Finset.univ.filter fun u => u.val ∈ E.map Prod.fst ++ E.map Prod.snd

private theorem mem_operands {u : Fin n} : u ∈ operands n E ↔ Operand E u.val := by
  simp [operands, Operand]

private theorem mem_active {u : Fin n} :
    u ∈ active n E ↔ (∃ e ∈ E, e.1 = u.val) ∨ Operand E u.val := by
  simp [active, Operand]

private theorem endpoints {u v : Fin n} (h : (u.val, v.val) ∈ E) :
    u ∈ active n E ∧ v ∈ active n E :=
  ⟨mem_active.mpr (.inl ⟨_, h, rfl⟩), mem_active.mpr (.inr ⟨_, h, rfl⟩)⟩

private theorem card_le_length {s : Finset (Fin n)} {l : List ℕ}
    (h : ∀ u ∈ s, u.val ∈ l) : s.card ≤ l.length := by
  rw [← Finset.card_image_of_injective s Fin.val_injective]
  exact (Finset.card_le_card (Finset.image_subset_iff.mpr fun u hu =>
    List.mem_toFinset.mpr (h u hu))).trans (List.toFinset_card_le l)

private theorem card_active : (active n E).card ≤ 2 * E.length := by
  have h : (active n E).card ≤ (E.map Prod.fst ++ E.map Prod.snd).length :=
    card_le_length fun _ hu => (Finset.mem_filter.mp hu).2
  simpa [two_mul] using h

private theorem card_operands : (operands n E).card ≤ E.length := by
  have h : (operands n E).card ≤ (E.map Prod.snd).length :=
    card_le_length fun _ hu => (Finset.mem_filter.mp hu).2
  simpa using h

private theorem rank (f : Fin n → ℕ) (hf : Function.Injective f) :
    ∃ p : Equiv.Perm (Fin n), ∀ u v, (p u).val < (p v).val ↔ f u < f v := by
  classical
  let e := Equiv.ofInjective f hf
  let _ : Fintype (Set.range f) := Fintype.ofEquiv _ e
  let o := monoEquivOfFin (Set.range f) ((Fintype.card_congr e).symm.trans (Fintype.card_fin n))
  exact ⟨e.trans o.symm.toEquiv, fun u v => o.symm.lt_iff_lt (x := e u) (y := e v)⟩

-- The inverse permutation assigns ranks to vertices. Every unnamed vertex comes after all
-- endpoints, and the chosen timestamps order the endpoints, even if the list repeats a row.
private theorem rankedRows {R : List (ℕ × ℕ × List ℕ)} (hr : RowsOK (n, E, K) R)
    (cover : ∀ u ∈ active n E, Covers R u.val) :
    ∃ (p : Equiv.Perm (Fin n)) (r : Fin n → ℕ × ℕ × List ℕ),
      (∀ u ∈ active n E, r u ∈ R ∧ (r u).1 = u.val) ∧
      (∀ u ∈ active n E, ∀ v ∉ active n E, (p u).val < (p v).val) ∧
      ∀ u ∈ active n E, ∀ v ∈ active n E, (p u).val < (p v).val ↔ (r u).2.1 < (r v).2.1 := by
  classical
  have pick : ∀ u : Fin n, ∃ r : ℕ × ℕ × List ℕ, u ∈ active n E → r ∈ R ∧ r.1 = u.val := by
    intro u
    by_cases hu : u ∈ active n E
    · obtain ⟨r, h, e⟩ := cover u hu
      exact ⟨r, fun _ => ⟨h, e⟩⟩
    · exact ⟨(0, 0, []), fun h => (hu h).elim⟩
  choose r h using pick
  let f (u : Fin n) := if u ∈ active n E then (r u).2.1 else n + u.val
  have lt (u) (hu : u ∈ active n E) (v) (hv : v ∉ active n E) : f u < f v := by
    simp only [f, hu, hv, ↓reduceIte]
    exact lt_of_lt_of_le (hr _ (h u hu).1).1 (Nat.le_add_right _ _)
  have inj : Function.Injective f := by
    intro u v e
    by_cases hu : u ∈ active n E <;> by_cases hv : v ∈ active n E
    · simp only [f, hu, hv, ↓reduceIte] at e
      have he := ((hr _ (h v hv).1).2.2.2 _ (h u hu).1).1 e
      exact Fin.ext ((h u hu).2.symm.trans (he.trans (h v hv).2))
    · exact ((lt u hu v hv).ne e).elim
    · exact ((lt v hv u hu).ne e.symm).elim
    · apply Fin.ext
      simpa [f, hu, hv] using e
  obtain ⟨p, hp⟩ := rank f inj
  exact ⟨p, r, h, fun u hu v hv => (hp u v).mpr (lt u hu v hv),
    fun u hu v hv => by simp only [hp, f, hu, hv, ↓reduceIte]⟩

-- The minimal register set at cut k: keep a computed value if it was just computed, if it is
-- an output, or if some future operation still needs it.
open Classical in
private noncomputable def live (E : List (ℕ × ℕ)) (p : Equiv.Perm (Fin n)) (k : ℕ) :=
  Finset.univ.filter fun u : Fin n => (p u).val < k ∧
    ((p u).val + 1 = k ∨ u ∉ operands n E ∨ ∃ w, k ≤ (p w).val ∧ (w.val, u.val) ∈ E)

private theorem mem_live {u : Fin n} {k : ℕ} {p : Equiv.Perm (Fin n)} :
    u ∈ live E p k ↔ (p u).val < k ∧
      ((p u).val + 1 = k ∨ u ∉ operands n E ∨ ∃ w, k ≤ (p w).val ∧ (w.val, u.val) ∈ E) := by
  simp only [live, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem realise {p : Equiv.Perm (Fin n)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (order : ∀ u v : Fin n, (u.val, v.val) ∈ E → (p v).val < (p u).val)
    (bound : ∀ k ≤ n, (live E p k).card ≤ K) :
    RegisterSufficiencyFeasible (n, E, K) := by
  refine ⟨p.symm, fun k => live E p k.val, fun k => bound _ (Nat.le_of_lt_succ k.isLt),
    ?_, ?_, ?_⟩
  · ext u
    simp [mem_live]
  · intro u hu
    refine mem_live.mpr ⟨(p u).isLt, .inr (.inl fun h => ?_)⟩
    obtain ⟨⟨a, b⟩, he, hb⟩ := mem_operands.mp h
    change b = u.val at hb
    subst b
    exact hu ⟨a, (hE _ he).1⟩ he
  · intro k
    change p.symm k ∈ live E p (k.val + 1) ∧
      live E p (k.val + 1) \ {p.symm k} ⊆ live E p k.val ∧
      ∀ u : Fin n, ((p.symm k).val, u.val) ∈ E → u ∈ live E p k.val
    refine ⟨by simp [mem_live], ?_, fun u hu => ?_⟩
    · intro u hu
      obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hu
      have ne : (p u).val ≠ k.val := fun e => hn (Finset.mem_singleton.mpr
        (p.eq_symm_apply.mpr (Fin.ext e)))
      obtain ⟨lt, h⟩ := mem_live.mp h
      refine mem_live.mpr ⟨by omega, ?_⟩
      rcases h with h | h | ⟨w, hw, he⟩
      · omega
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨w, by omega, he⟩)
    · have lt := order _ _ hu
      rw [Equiv.apply_symm_apply] at lt
      exact mem_live.mpr ⟨lt, .inr (.inr ⟨p.symm k, by simp, hu⟩)⟩

private theorem sound {c : Cert} (h : Accept (n, E, K) c) :
    WellFormed (n, E, K) ∧ RegisterSufficiencyFeasible (n, E, K) := by
  obtain ⟨I, D, m, y, R⟩ := c
  change 0 < K ∧ Distinct I E (0, 0) ∧ Distinct I D 0 ∧ D.length = m ∧ m + y = n ∧
    y ≤ K ∧ (∀ u ∈ D, Operand E u) ∧
    (∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ Covers R e.1 ∧ Covers R e.2) ∧ RowsOK (n, E, K) R at h
  obtain ⟨hk, de, dd, hm, hy, hl, hd, he, hr⟩ := h
  have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n := fun e ha => ⟨(he e ha).1, (he e ha).2.1⟩
  have out : (operands n E)ᶜ.card ≤ K := by
    have sub : D.toFinset ⊆ (operands n E).image Fin.val := by
      intro u hu
      obtain ⟨e, ha, rfl⟩ := hd u (List.mem_toFinset.mp hu)
      exact Finset.mem_image.mpr ⟨⟨e.2, (hE _ ha).2⟩, mem_operands.mpr ⟨e, ha, rfl⟩, rfl⟩
    have le := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [List.toFinset_card_of_nodup dd.nodup] at le
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have cover : ∀ u ∈ active n E, Covers R u.val := by
    intro u hu
    rcases mem_active.mp hu with ⟨e, ha, eq⟩ | ⟨e, ha, eq⟩
    · exact eq ▸ (he e ha).2.2.1
    · exact eq ▸ (he e ha).2.2.2
  obtain ⟨p, r, pick, before, cmp⟩ := rankedRows hr cover
  have order : ∀ u v : Fin n, (u.val, v.val) ∈ E → (p v).val < (p u).val := by
    intro u v a
    obtain ⟨hu, hv⟩ := endpoints a
    apply (cmp v hv u hu).mpr
    apply ((hr _ (pick u hu).1).2.2.2 _ (pick v hv).1).2.1
    rw [(pick u hu).2, (pick v hv).2]
    exact a
  have acyclic : ∀ u v, Relation.TransGen (Graph (n, E, K)).Adj u v →
      (p v).val < (p u).val := by
    intro u v path
    induction path with
    | single a => exact order _ _ a
    | tail _ a ih => exact (order _ _ a).trans ih
  refine ⟨⟨de.nodup, hE, fun u ha => lt_irrefl _ (acyclic u u ha), hk⟩, realise hE order ?_⟩
  rintro (_ | k) hk'
  · have hz : live E p 0 = ∅ := by ext; simp [mem_live]
    simp [hz]
  let v := p.symm ⟨k, hk'⟩
  have pv : (p v).val = k := by simp [v]
  by_cases hv : v ∈ active n E
  · have row := hr _ (pick v hv).1
    refine (card_le_length (l := (r v).2.2) ?_).trans (le_of_not_gt row.2.1)
    intro u hu
    obtain ⟨hlt, reason⟩ := mem_live.mp hu
    have ha : u ∈ active n E := by
      by_contra hn
      have := before v hv u hn
      omega
    rw [← (pick u ha).2]
    have le : (r u).2.1 ≤ (r v).2.1 := by
      apply le_of_not_gt
      rw [← cmp v hv u ha]
      omega
    have needed := (row.2.2.2 _ (pick u ha).1).2.2 le
    rcases reason with eq | hno | ⟨w, hw, a⟩
    · have e : u = v := p.injective (Fin.ext (by omega))
      rw [e]
      exact row.2.2.1
    · exact needed.1 (by rw [(pick u ha).2, ← mem_operands]; exact hno)
    · have hw' := (endpoints a).1
      apply needed.2 _ (pick w hw').1 ((cmp v hv w hw').mp (by omega))
      rw [(pick w hw').2, (pick u ha).2]
      exact a
  · refine (Finset.card_le_card ?_).trans out
    intro u hu
    apply Finset.mem_compl.mpr
    obtain ⟨_, eq | hno | ⟨w, hw, a⟩⟩ := mem_live.mp hu
    · have e : u = v := p.injective (Fin.ext (by omega))
      subst u
      exact fun h => hv (mem_active.mpr (.inr (mem_operands.mp h)))
    · exact hno
    · have := before w (endpoints a).1 v hv
      omega

/-! ### Extracting a certificate -/

-- A value present at a later cut was already present at any earlier cut after its computation.
-- In particular, it cannot occur before it is computed, since the initial set is empty.
private theorem retained {v : Equiv.Perm (Fin n)} {S : Fin (n + 1) → Finset (Fin n)}
    (step : ∀ k : Fin n, S k.succ \ {v k} ⊆ S k.castSucc) (u : Fin n)
    (j : Fin (n + 1)) (hu : u ∈ S j) (i : Fin (n + 1)) (hij : i ≤ j)
    (hi : (v.symm u).val < i.val ∨ j.val ≤ (v.symm u).val) : u ∈ S i := by
  induction j using Fin.induction with
  | zero =>
    have eq : i = 0 := le_antisymm hij (Fin.zero_le _)
    exact eq.symm ▸ hu
  | succ j ih =>
    by_cases e : i = j.succ
    · exact e.symm ▸ hu
    have lt : i.val < j.val + 1 := lt_of_le_of_ne hij (fun h => e (Fin.ext h))
    change _ ∨ j.val + 1 ≤ _ at hi
    have ne : u ≠ v j := by
      intro eq
      rw [eq, Equiv.symm_apply_apply] at hi
      omega
    have prev := step j (Finset.mem_sdiff.mpr ⟨hu, by simpa using ne⟩)
    exact ih prev (show i.val ≤ j.val by omega) (by rw [Fin.val_castSucc]; omega)

-- The certificate names the vertices of a set `s` by the list `s.toList.map Fin.val`.
private theorem names_length (s : Finset (Fin n)) :
    (s.toList.map Fin.val).length = s.card := by
  simp

private theorem mem_names {u : Fin n} {s : Finset (Fin n)} :
    u.val ∈ s.toList.map Fin.val ↔ u ∈ s := by
  simp [Fin.val_inj]

private theorem names_lt {s : Finset (Fin n)} {a : ℕ} (h : a ∈ s.toList.map Fin.val) :
    a < n := by
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
  exact u.isLt

private noncomputable def rows (E : List (ℕ × ℕ)) (v : Equiv.Perm (Fin n))
    (S : Fin (n + 1) → Finset (Fin n)) : List (ℕ × ℕ × List ℕ) :=
  (active n E).toList.map fun u =>
    (u.val, (v.symm u).val, (S (v.symm u).succ ∩ active n E).toList.map Fin.val)

private theorem rows_ok {v : Equiv.Perm (Fin n)} {S : Fin (n + 1) → Finset (Fin n)}
    (size : ∀ k, (S k).card ≤ K) (empty : S 0 = ∅)
    (final : ∀ u, (∀ w : Fin n, (w.val, u.val) ∉ E) → u ∈ S (Fin.last n))
    (step : ∀ k : Fin n, v k ∈ S k.succ ∧ S k.succ \ {v k} ⊆ S k.castSucc ∧
      ∀ u : Fin n, ((v k).val, u.val) ∈ E → u ∈ S k.castSucc) :
    RowsOK (n, E, K) (rows E v S) := by
  have stay := retained (v := v) (S := S) (fun k => (step k).2.1)
  have reads (w u : Fin n) (h : (w.val, u.val) ∈ E) : u ∈ S (v.symm w).castSucc :=
    (step (v.symm w)).2.2 u (by simpa using h)
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  have ha' := Finset.mem_toList.mp ha
  refine ⟨(v.symm a).isLt, not_lt.mpr ?_, mem_names.mpr ?_, ?_⟩
  · rw [names_length]
    exact (Finset.card_le_card Finset.inter_subset_left).trans (size _)
  · exact Finset.mem_inter.mpr ⟨by simpa using (step (v.symm a)).1, ha'⟩
  intro s hs
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
  have hb' := Finset.mem_toList.mp hb
  dsimp only
  refine ⟨fun e => congrArg Fin.val (v.symm.injective (Fin.ext e)), fun h => ?_, fun le => ?_⟩
  · by_contra! hle
    have h0 := stay b _ (reads a b h) 0 (Fin.zero_le _) (.inr hle)
    simp [empty] at h0
  · have lt : (v.symm b).val < (v.symm a).succ.val := Nat.lt_succ_of_le le
    refine ⟨fun ho => mem_names.mpr (Finset.mem_inter.mpr ⟨?_, hb'⟩), ?_⟩
    · have hlast := final b (fun w hw => ho ⟨_, hw, rfl⟩)
      exact stay b _ hlast _ (Fin.le_last _) (.inl lt)
    · intro q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hq
      intro hw he
      exact mem_names.mpr (Finset.mem_inter.mpr ⟨stay b _ (reads w b he) _ hw (.inl lt), hb'⟩)

private theorem complete (hw : WellFormed (n, E, K))
    (hf : RegisterSufficiencyFeasible (n, E, K)) :
    ∃ (v : Equiv.Perm (Fin n)) (S : Fin (n + 1) → Finset (Fin n)),
      Accept (n, E, K) (List.range (E.length + 1), (operands n E).toList.map Fin.val,
        (operands n E).card, n - (operands n E).card, rows E v S) := by
  obtain ⟨v, S, size, empty, final, step⟩ := hf
  have out : (operands n E)ᶜ ⊆ S (Fin.last n) := by
    intro u hu
    exact final u fun w h => Finset.mem_compl.mp hu (mem_operands.mpr ⟨_, h, rfl⟩)
  have le := (Finset.card_le_card out).trans (size _)
  rw [Finset.card_compl, Fintype.card_fin] at le
  have nd : ((operands n E).toList.map Fin.val).Nodup :=
    (Finset.nodup_toList _).map Fin.val_injective
  have cov (u : Fin n) (hu : u ∈ active n E) : Covers (rows E v S) u.val :=
    ⟨_, List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩, rfl⟩
  have card : (operands n E).card ≤ n := by simpa using Finset.card_le_univ (operands n E)
  refine ⟨v, S, hw.2.2.2, distinct_range hw.1 _ le_rfl,
    distinct_range nd _ (by rw [names_length]; exact card_operands), names_length _,
    Nat.add_sub_of_le card, le, ?_, ?_, rows_ok size empty final step⟩
  · intro u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    exact mem_operands.mp (Finset.mem_toList.mp ha)
  · intro e he
    obtain ⟨ha, hb⟩ := hw.2.1 e he
    refine ⟨ha, hb, cov ⟨e.1, ha⟩ ?_, cov ⟨e.2, hb⟩ ?_⟩
    · exact mem_active.mpr (.inl ⟨_, he, rfl⟩)
    · exact mem_active.mpr (.inr ⟨_, he, rfl⟩)

private theorem short {x : List Bool} (hx : bitDecode x = some (n, E, K))
    (v : Equiv.Perm (Fin n)) (S : Fin (n + 1) → Finset (Fin n)) :
    (bitEncode ((List.range (E.length + 1), (operands n E).toList.map Fin.val, (operands n E).card,
      n - (operands n E).card, rows E v S) : Cert)).length ≤ 128 * (x.length + 1) ^ 3 := by
  let N := x.length + 1
  have hE := decoded_middle_list_length_le hx
  have hn : n.size ≤ N := by
    obtain ⟨p, r, e, hp, _⟩ := decoded_pair_parts hx
    have h := size_decodeNat_le p
    rw [Option.some.inj hp] at h
    unfold N
    rw [e, List.length_append, length_delimit]
    omega
  have hi : (bitEncode (List.range (E.length + 1))).length ≤ N * (2 * N + 1) := by
    apply bounded_nat_list_encode_length_le
    · simp [N, hE]
    · intro a ha
      exact (List.mem_range.mp ha).trans_le (Nat.succ_le_succ hE)
  have ns (s : Finset (Fin n)) :
      (bitEncode (s.toList.map Fin.val)).length ≤ s.card * (2 * N + 1) := by
    rw [← names_length s]
    exact list_nat_encode_length_le _ _ fun _ h => (Nat.size_le_size (names_lt h).le).trans hn
  have hd := (ns (operands n E)).trans (Nat.mul_le_mul_right _
    (card_operands.trans (hE.trans (Nat.le_succ _))))
  have hc : (operands n E).card ≤ n := by simpa using Finset.card_le_univ (operands n E)
  have hm := (Nat.size_le_size hc).trans hn
  have hy := (Nat.size_le_size (Nat.sub_le n (operands n E).card)).trans hn
  have ha : (active n E).card ≤ 2 * N :=
    card_active.trans (Nat.mul_le_mul_left _ (hE.trans (Nat.le_succ _)))
  let B := 4 * N + 2 + 2 * N * (2 * N + 1)
  have hr : (bitEncode (rows E v S)).length ≤ 2 * N * (2 * B + 1) := by
    refine (length_encode_list_le B _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro r h
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
      let t := v.symm a
      let s := S t.succ ∩ active n E
      have hs := (ns s).trans (Nat.mul_le_mul_right _
        ((Finset.card_le_card Finset.inter_subset_right).trans ha))
      have h₁ := (Nat.size_le_size a.isLt.le).trans hn
      have h₂ := (Nat.size_le_size t.isLt.le).trans hn
      change (delimit (bitEncode a.val) ++
        (delimit (bitEncode t.val) ++ bitEncode (s.toList.map Fin.val))).length ≤ B
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, B]
      omega
    · simpa [rows] using ha
  change (delimit (bitEncode (List.range (E.length + 1))) ++
    (delimit (bitEncode ((operands n E).toList.map Fin.val)) ++
      (delimit (bitEncode (operands n E).card) ++
        (delimit (bitEncode (n - (operands n E).card)) ++ bitEncode (rows E v S))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have bound : 2 * (N * (2 * N + 1)) + 1 + (2 * (N * (2 * N + 1)) + 1 +
      (2 * N + 1 + (2 * N + 1 + 2 * N * (2 * B + 1)))) ≤ 128 * (x.length + 1) ^ 3 := by
    unfold B N
    nlinarith only [Nat.zero_le (x.length ^ 3), Nat.zero_le (x.length ^ 2), Nat.zero_le x.length]
  change (bitEncode ((operands n E).toList.map Fin.val)).length ≤ N * (2 * N + 1) at hd
  exact le_trans (by omega) bound

end

/-! ### Membership on arbitrary bit strings -/

/-- **REGISTER SUFFICIENCY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem registerSufficiency_mem_NP :
    registerSufficiencyDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have ns := polyDecodable_list hn
  have hi : PolyDecodable RegisterSufficiencyInstance := polyDecodable_prod hn
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn)
  have rs := polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn ns))
  have hc : PolyDecodable Cert := polyDecodable_prod ns (polyDecodable_prod ns
    (polyDecodable_prod hn (polyDecodable_prod hn rs)))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ RegisterSufficiencyFeasible i)
    hi hc (Polynomial.C 128 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    testAccept (fun i c h => ?_) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := RegisterSufficiencyInstance) x <;> simp [registerSufficiencyDec, hx]
  · obtain ⟨n, E, K⟩ := i
    exact sound h
  · obtain ⟨n, E, K⟩ := i
    obtain ⟨v, S, h⟩ := complete hg.1 hg.2
    exact ⟨_, h, by simpa using short hx v S⟩

end MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency
