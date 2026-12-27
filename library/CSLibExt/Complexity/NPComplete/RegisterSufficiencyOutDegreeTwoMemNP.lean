/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fin.Tuple.Sort

/-!
# REGISTER SUFFICIENCY with at most two operands belongs to NP

* `registerSufficiencyOutDegreeTwo_mem_NP`: REGISTER SUFFICIENCY restricted to digraphs of
  out-degree at most `2` (every vertex has at most two operands), as decided on bit strings by
  `registerSufficiencyOutDegreeTwoDec`, belongs to `Cslib.Complexity.NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwo

open RegisterSufficiency (RegisterSufficiencyInstance RegisterSufficiencyFeasible Graph)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)
open ResourceConstrainedScheduling (polyAddEq)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

-- The vertex count is written in binary, so even a permutation of the vertices can take
-- exponentially many bits. The certificate therefore gives timestamps and live values only for
-- the endpoints of arcs. A vertex on no arc is an output and can be computed last, so for those
-- vertices it is enough that the outputs fit in the registers: the certificate lists distinct
-- operands and gives the binary counts of operands and outputs, whose sum is checked with
-- `ResourceConstrainedScheduling.polyAddEq`. The listed operands need only bound their number
-- from below.
private abbrev Cert := ℕ × ℕ × List ℕ × List (ℕ × ℕ × List ℕ)

/-- A form of the out-degree check using only bounded quantifiers and equality. -/
private def Degree (E : List (ℕ × ℕ)) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, b.1 = a.1 → c.1 = a.1 →
    b.2 = a.2 ∨ c.2 = a.2 ∨ b.2 = c.2

private theorem degree_iff {E : List (ℕ × ℕ)} (h : E.Nodup) :
    Degree E ↔ ∀ a ∈ E, E.countP (fun b => b.1 = a.1) ≤ 2 := by
  have aux (a : ℕ × ℕ) (ha : a ∈ E) :
      (∀ b ∈ E, ∀ c ∈ E, b.1 = a.1 → c.1 = a.1 → b.2 = a.2 ∨ c.2 = a.2 ∨ b.2 = c.2) ↔
        E.countP (fun b => b.1 = a.1) ≤ 2 := by
    let F := E.filter fun b => b.1 = a.1
    have mem (b) : b ∈ F.toFinset ↔ b ∈ E ∧ b.1 = a.1 := by simp [F]
    have ea := Finset.card_erase_of_mem ((mem a).2 ⟨ha, rfl⟩)
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (h.filter _),
      show F.toFinset.card ≤ 2 ↔ (F.toFinset.erase a).card ≤ 1 by omega, Finset.card_le_one]
    simp only [Finset.mem_erase, mem]
    constructor
    · rintro g b ⟨hb, hbe, hba⟩ c ⟨hc, hce, hca⟩
      rcases g b hbe c hce hba hca with he | he | he
      · exact (hb (Prod.ext hba he)).elim
      · exact (hc (Prod.ext hca he)).elim
      · exact Prod.ext (hba.trans hca.symm) he
    · intro g b hb c hc hba hca
      by_cases h₁ : b = a
      · exact Or.inl (congrArg Prod.snd h₁)
      by_cases h₂ : c = a
      · exact Or.inr (Or.inl (congrArg Prod.snd h₂))
      exact Or.inr (Or.inr (congrArg Prod.snd (g b ⟨h₁, hb, hba⟩ c ⟨h₂, hc, hca⟩)))
  exact forall_congr' fun a => forall_congr' (aux a)

/-- Vertex, timestamp, and an upper bound by inclusion on the live values after the step.
The same vertex may be mentioned more than once but must always have the same timestamp. -/
private def RowsOK (n : ℕ) (E : List (ℕ × ℕ)) (K : ℕ) (R : List (ℕ × ℕ × List ℕ)) : Prop :=
  (∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2.length ≤ K) ∧
  (∀ r ∈ R, ∀ s ∈ R, (r.1 = s.1 → r.2.1 = s.2.1) ∧ (r.2.1 = s.2.1 → r.1 = s.1)) ∧
  (∀ e ∈ E, ∃ r ∈ R, ∃ s ∈ R, r.1 = e.1 ∧ s.1 = e.2 ∧ s.2.1 < r.2.1) ∧
  ∀ r ∈ R, ∀ s ∈ R, s.2.1 ≤ r.2.1 →
    (s.2.1 = r.2.1 ∨ (∀ e ∈ E, ¬e.2 = s.1) ∨
      ∃ t ∈ R, r.2.1 < t.2.1 ∧ ∃ e ∈ E, e.1 = t.1 ∧ e.2 = s.1) →
      ∃ u ∈ r.2.2, u = s.1

/-- The check on an instance `(n, E, K)` and a certificate `(d, f, D, R)`: `E` has no repeated
arc and satisfies `Degree`, `0 < K`, `d + f = n`, `f ≤ K`, `D` lists `d` distinct targets of arcs,
and the rows `R` pass `RowsOK`. -/
private def Check (i : RegisterSufficiencyInstance) (c : Cert) : Prop :=
  i.2.1.Nodup ∧ Degree i.2.1 ∧ 0 < i.2.2 ∧
  c.1 + c.2.1 = i.1 ∧ c.2.1 ≤ i.2.2 ∧ c.2.2.1.length = c.1 ∧ c.2.2.1.Nodup ∧
  (∀ u ∈ c.2.2.1, ∃ e ∈ i.2.1, e.2 = u) ∧ RowsOK i.1 i.2.1 i.2.2 c.2.2.2

section Schedule

variable {n K : ℕ} {E : List (ℕ × ℕ)}

private abbrev Edge (E : List (ℕ × ℕ)) (v u : Fin n) : Prop := (v.val, u.val) ∈ E

private def heads (n : ℕ) (E : List (ℕ × ℕ)) : Finset (Fin n) :=
  Finset.univ.filter fun u => u.val ∈ E.map Prod.snd

private def support (n : ℕ) (E : List (ℕ × ℕ)) : Finset (Fin n) :=
  Finset.univ.filter fun u => u.val ∈ E.map Prod.fst ++ E.map Prod.snd

private theorem count_support (n : ℕ) (E : List (ℕ × ℕ)) : (support n E).card ≤ 2 * E.length := by
  have h := Finset.card_le_card_of_injOn (s := support n E)
    (t := (E.map Prod.fst ++ E.map Prod.snd).toFinset) Fin.val
    (fun _ hu => List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2) Fin.val_injective.injOn
  simpa [two_mul] using h.trans (List.toFinset_card_le _)

private theorem no_use (hE : ∀ a : ℕ × ℕ, a ∈ E → a.1 < n ∧ a.2 < n) (u : Fin n) :
    u ∉ heads n E ↔ ∀ w, ¬Edge E w u := by
  simp only [heads, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
  constructor
  · exact fun h w he => h ⟨(w.val, u.val), he, rfl⟩
  · rintro h ⟨⟨x, y⟩, ha, hy⟩
    exact h ⟨x, (hE _ ha).1⟩ (by simpa [Edge, ← show y = u.val from hy] using ha)

-- At the step computing `y`, a previously computed value must still be held if it is an output
-- or a later step needs it, and keeping just these values and `y` suffices. This compares only
-- timestamps, so gaps between the certificate's timestamps do not matter.
open Classical in
/-- The minimal contents just after the step with timestamp `t`. -/
private noncomputable def live (E : List (ℕ × ℕ)) (q : Fin n → ℕ) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u => q u ≤ t ∧
    (q u = t ∨ u ∉ heads n E ∨ ∃ w, Edge E w u ∧ t < q w)

private theorem mem_live {q : Fin n → ℕ} {u : Fin n} {t : ℕ} :
    u ∈ live E q t ↔ q u ≤ t ∧
      (q u = t ∨ u ∉ heads n E ∨ ∃ w, Edge E w u ∧ t < q w) := by
  simp only [live, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A topological order with small live sets gives a legal sequence of register sets. -/
private theorem schedule (hE : ∀ a : ℕ × ℕ, a ∈ E → a.1 < n ∧ a.2 < n)
    (q : Fin n → ℕ) (hq : Function.Injective q)
    (ht : ∀ v u, Edge E v u → q u < q v) (hb : ∀ v, (live E q (q v)).card ≤ K) :
    RegisterSufficiencyFeasible (n, E, K) := by
  obtain ⟨v, hm⟩ : ∃ v : Equiv.Perm (Fin n), StrictMono (q ∘ v) :=
    ⟨Tuple.sort q, (Tuple.monotone_sort q).strictMono_of_injective
      (hq.comp (Tuple.sort q).injective)⟩
  let S : Fin (n + 1) → Finset (Fin n) := Fin.cases ∅ fun k => live E q (q (v k))
  have prev (k : Fin n) (u : Fin n) (hu : q u < q (v k))
      (hp : u ∉ heads n E ∨ ∃ w, Edge E w u ∧ q (v k) ≤ q w) : u ∈ S k.castSucc := by
    have hu' : v.symm u < k := hm.lt_iff_lt.mp (by simpa using hu)
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j.succ = k.castSucc := by
      refine ⟨⟨k.val - 1, by omega⟩, Fin.ext ?_⟩
      simp only [Fin.val_succ, Fin.val_castSucc]; omega
    have hj' : j.val + 1 = k.val := congrArg Fin.val hj
    have hjk : j < k := by omega
    have hle : v.symm u ≤ j := by omega
    rw [← hj]
    change u ∈ live E q (q (v j))
    refine mem_live.mpr ⟨by simpa using hm.monotone hle, Or.inr ?_⟩
    rcases hp with ho | ⟨w, hw, htw⟩
    · exact Or.inl ho
    · exact Or.inr ⟨w, hw, lt_of_lt_of_le (hm hjk) htw⟩
  refine ⟨v, S, ?_, rfl, ?_, ?_⟩
  · exact Fin.cases (by simp [S]) (fun k => hb (v k))
  · intro u ho
    have ho' : u ∉ heads n E := (no_use hE u).mpr ho
    have hu : u.val < n := u.isLt
    let j : Fin n := ⟨n - 1, by omega⟩
    have hj : Fin.last n = j.succ := Fin.ext (by simp [j]; omega)
    change u ∈ S (Fin.last n)
    rw [hj]
    change u ∈ live E q (q (v j))
    have hlast : v.symm u ≤ j := by change (v.symm u).val ≤ n - 1; omega
    exact mem_live.mpr ⟨by simpa using hm.monotone hlast, Or.inr (Or.inl ho')⟩
  · intro k
    change v k ∈ live E q (q (v k)) ∧ live E q (q (v k)) \ {v k} ⊆ S k.castSucc ∧
      ∀ u, Edge E (v k) u → u ∈ S k.castSucc
    refine ⟨mem_live.mpr ⟨le_rfl, Or.inl rfl⟩, ?_, fun u hu =>
      prev k u (ht _ _ hu) (Or.inr ⟨v k, hu, le_rfl⟩)⟩
    intro u hu
    obtain ⟨h, hne⟩ := Finset.mem_sdiff.mp hu
    have hn : q u ≠ q (v k) := fun eq => hne (Finset.mem_singleton.mpr (hq eq))
    obtain ⟨hle, hp⟩ := mem_live.mp h
    apply prev k u (lt_of_le_of_ne hle hn)
    rcases hp with eq | ho | ⟨w, hw, htw⟩
    · contradiction
    · exact Or.inl ho
    · exact Or.inr ⟨w, hw, htw.le⟩

/-- An instance with a certificate that passes the check is well formed and has a computation
with at most `K` registers. -/
private theorem check_sound {c : Cert} (hc : Check (n, E, K) c) :
    WellFormed (n, E, K) ∧ RegisterSufficiencyFeasible (n, E, K) := by
  -- The vertices without a row lie on no arc; they are scheduled after the listed rows.
  classical
  obtain ⟨d, f, D, R⟩ := c
  simp only [Check, RowsOK] at hc
  obtain ⟨hnd, hdeg, hk, hsum, hf, hlen, hd, hD, hb, hcon, he, hr⟩ := hc
  have hE : ∀ a ∈ E, a.1 < n ∧ a.2 < n := by
    intro a ha
    obtain ⟨r, hr, s, hs, h₁, h₂, -⟩ := he a ha
    rw [← h₁, ← h₂]
    exact ⟨(hb _ hr).1, (hb _ hs).1⟩
  have hout : (heads n E)ᶜ.card ≤ K := by
    have sub : D.toFinset ⊆ (heads n E).image Fin.val := by
      intro u hu
      obtain ⟨e, he', rfl⟩ := hD u (List.mem_toFinset.mp hu)
      exact Finset.mem_image.mpr ⟨⟨e.2, (hE e he').2⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, List.mem_map.mpr ⟨e, he', rfl⟩⟩, rfl⟩
    have hcard := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [List.toFinset_card_of_nodup hd] at hcard
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  let Has (u : Fin n) := ∃ r ∈ R, r.1 = u.val
  let q (u : Fin n) := if h : Has u then h.choose.2.1 else n + u.val
  have time (u : Fin n) (r : ℕ × ℕ × List ℕ) (hr : r ∈ R) (hu : r.1 = u.val) : q u = r.2.1 := by
    have h : Has u := ⟨r, hr, hu⟩
    rw [show q u = h.choose.2.1 by simp [q, h]]
    exact (hcon _ h.choose_spec.1 _ hr).1 (h.choose_spec.2.trans hu.symm)
  have listed (u : Fin n) : q u < n → Has u := by
    intro h
    by_contra hn
    simp [q, hn] at h
  have early (u : Fin n) (h : Has u) : q u < n := by
    obtain ⟨r, hr, hu⟩ := h
    rw [time u r hr hu]
    exact (hb r hr).2.1
  have inj : Function.Injective q := by
    intro u v huv
    by_cases h : q u < n
    · obtain ⟨r, hr, hu⟩ := listed u h
      obtain ⟨s, hs, hv⟩ := listed v (huv ▸ h)
      rw [time u r hr hu, time v s hs hv] at huv
      exact Fin.ext (hu.symm.trans (((hcon r hr s hs).2 huv).trans hv))
    · have h₁ : ¬Has u := mt (early u) h
      have h₂ : ¬Has v := mt (early v) (huv ▸ h)
      simpa [q, h₁, h₂, Fin.ext_iff] using huv
  have arcs (w u : Fin n) (ha : Edge E w u) : Has w ∧ Has u ∧ q u < q w := by
    obtain ⟨r, hr, s, hs, hw, hu, hlt⟩ := he _ ha
    exact ⟨⟨r, hr, hw⟩, ⟨s, hs, hu⟩, by rw [time w r hr hw, time u s hs hu]; exact hlt⟩
  have top (w u : Fin n) (ha : Edge E w u) := (arcs w u ha).2.2
  have acyc (w u : Fin n) (path : Relation.TransGen (Graph (n, E, K)).Adj w u) : q u < q w := by
    induction path with
    | single h => exact top _ _ h
    | tail _ h ih => exact lt_trans (top _ _ h) ih
  refine ⟨⟨⟨hnd, hE, fun v h => lt_irrefl _ (acyc v v h), hk⟩, (degree_iff hnd).mp hdeg⟩,
    schedule hE q inj top ?_⟩
  intro v
  by_cases hv : Has v
  · have hvt := early v hv
    obtain ⟨r, hrr, hrv⟩ := hv
    have tr := time v r hrr hrv
    refine le_trans (Finset.card_le_card_of_injOn (t := r.2.2.toFinset) Fin.val ?_
      Fin.val_injective.injOn) ((List.toFinset_card_le _).trans (hb _ hrr).2.2)
    intro u hu
    obtain ⟨hle, hneed⟩ := mem_live.mp hu
    obtain ⟨s, hs, hsu⟩ := listed u (lt_of_le_of_lt hle hvt)
    have ts := time u s hs hsu
    apply List.mem_toFinset.mpr
    suffices ∃ x ∈ r.2.2, x = s.1 by simpa [hsu] using this
    apply hr r hrr s hs (by omega)
    rcases hneed with eq | ho | ⟨w, hw, htw⟩
    · exact Or.inl (by omega)
    · right; left
      intro e he' heq
      exact ho (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        List.mem_map.mpr ⟨e, he', heq.trans hsu⟩⟩)
    · obtain ⟨t, ht, htw'⟩ := (arcs w u hw).1
      exact Or.inr (Or.inr ⟨t, ht, by rw [← tr, ← time w t ht htw']; exact htw,
        (w.val, u.val), hw, htw'.symm, hsu.symm⟩)
  · refine (Finset.card_le_card ?_).trans hout
    intro u hu
    apply Finset.mem_compl.mpr
    rw [no_use hE]
    intro w hw
    have hlate := mt (listed v) hv
    obtain ⟨-, hneed⟩ := mem_live.mp hu
    rcases hneed with eq | ho | ⟨z, hz, htz⟩
    · exact hv (inj eq ▸ (arcs w u hw).2.1)
    · exact (no_use hE u).mp ho w hw
    · exact hlate (htz.trans (early z (arcs z u hz).1))

/-- If the register sets start empty and each step adds at most the value it computes, a value
held after `k` steps was computed by one of them and is held after every step from its
computation up to step `k`. -/
private theorem held (v : Equiv.Perm (Fin n)) (S : Fin (n + 1) → Finset (Fin n))
    (hzero : S 0 = ∅) (hstep : ∀ j : Fin n, S j.succ \ {v j} ⊆ S j.castSucc)
    (u : Fin n) (k : Fin (n + 1)) (hu : u ∈ S k) :
    (v.symm u).val < k.val ∧ ∀ j : Fin n, v.symm u ≤ j → j.val < k.val → u ∈ S j.succ := by
  induction k using Fin.induction with
  | zero => simp [hzero] at hu
  | succ k ih =>
    by_cases he : u = v k
    · subst u
      rw [v.symm_apply_apply]
      refine ⟨by simp, fun j hj hj' => ?_⟩
      rw [show j = k from le_antisymm (Nat.le_of_lt_succ hj') hj]
      exact hu
    have h := ih (hstep k (Finset.mem_sdiff.mpr ⟨hu, by simpa using he⟩))
    simp only [Fin.val_castSucc] at h
    simp only [Fin.val_succ]
    refine ⟨by omega, fun j hj hj' => ?_⟩
    rcases eq_or_ne j k with rfl | hn
    · exact hu
    · exact h.2 j hj (by omega)

/-- The size bound on a certificate for `n` vertices and `m` arcs: both counts are at most `n`,
every listed vertex and timestamp is below `n`, and every list, the row list included, has at
most `2 * m` entries. -/
private def Short (n m : ℕ) (c : Cert) : Prop :=
  c.1 ≤ n ∧ c.2.1 ≤ n ∧ c.2.2.1.length ≤ 2 * m ∧ (∀ u ∈ c.2.2.1, u < n) ∧
  c.2.2.2.length ≤ 2 * m ∧ ∀ r ∈ c.2.2.2, r.1 < n ∧ r.2.1 < n ∧
    r.2.2.length ≤ 2 * m ∧ ∀ u ∈ r.2.2, u < n

private theorem check_complete (hw : WellFormed (n, E, K))
    (hf : RegisterSufficiencyFeasible (n, E, K)) : ∃ c, Check (n, E, K) c ∧ Short n E.length c := by
  classical
  obtain ⟨⟨hnd, hE, -, hk⟩, hdeg⟩ := hw
  obtain ⟨v, S, hb, hzero, hfinal, hs⟩ := hf
  change Equiv.Perm (Fin n) at v
  change Fin (n + 1) → Finset (Fin n) at S
  dsimp only at hnd hE hk hdeg hb hzero hfinal hs
  let A := support n E
  let H := heads n E
  let vals (F : Finset (Fin n)) := F.toList.map Fin.val
  have mem (F : Finset (Fin n)) (x : ℕ) : x ∈ vals F ↔ ∃ u ∈ F, u.val = x := by
    simp [vals]
  have len (F : Finset (Fin n)) : (vals F).length = F.card := by simp [vals]
  have small (F : Finset (Fin n)) (x) (hx : x ∈ vals F) : x < n := by
    obtain ⟨u, -, rfl⟩ := (mem _ _).mp hx
    exact u.isLt
  have hH : H ⊆ A := fun u hu => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, List.mem_append.mpr (Or.inr (Finset.mem_filter.mp hu).2)⟩
  have ha : A.card ≤ 2 * E.length := count_support n E
  have hc : H.card + Hᶜ.card = n := by
    rw [Finset.card_compl, Fintype.card_fin]
    have : H.card ≤ n := by simpa using H.card_le_univ
    omega
  have ho : Hᶜ.card ≤ K := by
    refine (Finset.card_le_card ?_).trans (hb (Fin.last n))
    exact fun u hu => hfinal u ((no_use hE u).mp (Finset.mem_compl.mp hu))
  let row (u : Fin n) : ℕ × ℕ × List ℕ := (u.val, (v.symm u).val, vals (S (v.symm u).succ ∩ A))
  let R := A.toList.map row
  have rows (r) : r ∈ R ↔ ∃ u ∈ A, row u = r := by simp [R]
  have used (w u : Fin n) (he : Edge E w u) : u ∈ S (v.symm w).castSucc := by
    apply (hs _).2.2 u
    rw [v.apply_symm_apply]
    exact he
  have prev := held v S hzero (fun j => (hs j).2.1)
  refine ⟨(H.card, Hᶜ.card, vals H, R), ?_, ?_⟩
  · refine ⟨hnd, (degree_iff hnd).mpr hdeg, hk, hc, ho, len H,
      H.nodup_toList.map Fin.val_injective, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := (mem _ _).mp hx
      exact List.mem_map.mp (Finset.mem_filter.mp hu).2
    · intro r hr
      obtain ⟨u, -, rfl⟩ := (rows _).mp hr
      exact ⟨u.isLt, (v.symm u).isLt, (len _).le.trans
        ((Finset.card_le_card Finset.inter_subset_left).trans (hb _))⟩
    · intro r hr s hs'
      obtain ⟨u, -, rfl⟩ := (rows _).mp hr
      obtain ⟨w, -, rfl⟩ := (rows _).mp hs'
      simp [row, Fin.ext_iff.symm]
    · intro e he
      let w : Fin n := ⟨e.1, (hE e he).1⟩
      let u : Fin n := ⟨e.2, (hE e he).2⟩
      have hw : w ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨e, he, rfl⟩))⟩
      have hu : u ∈ A := hH (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        List.mem_map.mpr ⟨e, he, rfl⟩⟩)
      exact ⟨row w, (rows _).mpr ⟨w, hw, rfl⟩, row u, (rows _).mpr ⟨u, hu, rfl⟩,
        rfl, rfl, (prev u _ (used w u he)).1⟩
    · intro r hr s hs' hle hneed
      obtain ⟨y, -, rfl⟩ := (rows _).mp hr
      obtain ⟨u, hu, rfl⟩ := (rows _).mp hs'
      refine ⟨u.val, (mem _ _).mpr ⟨u, Finset.mem_inter.mpr ⟨?_, hu⟩, rfl⟩, rfl⟩
      rcases hneed with eq | hn | ⟨t, ht, hlt, e, he, hw, heu⟩
      · have eq' : v.symm u = v.symm y := Fin.ext eq
        have hv := (hs (v.symm y)).1
        rwa [← eq', v.apply_symm_apply, eq'] at hv
      · have hn' : u ∉ H := by
          intro h
          obtain ⟨e, he, hu'⟩ := List.mem_map.mp (Finset.mem_filter.mp h).2
          exact hn _ he hu'
        exact (prev u _ (hfinal u ((no_use hE u).mp hn'))).2 _ hle (v.symm y).isLt
      · obtain ⟨w, -, rfl⟩ := (rows _).mp ht
        have hedge : Edge E w u := by
          change e.1 = w.val at hw
          change e.2 = u.val at heu
          simpa [Edge, ← hw, ← heu] using he
        exact (prev u _ (used w u hedge)).2 _ hle hlt
  · refine ⟨by dsimp; omega, by dsimp; omega, (len H).le.trans ((Finset.card_le_card hH).trans ha),
      small H, by simpa [R] using ha, ?_⟩
    intro r hr
    obtain ⟨u, -, rfl⟩ := (rows _).mp hr
    exact ⟨u.isLt, (v.symm u).isLt, (len _).le.trans
      ((Finset.card_le_card Finset.inter_subset_right).trans ha), small _⟩

end Schedule

/-! ### Checking bounded quantifiers on the input and the certificate -/

-- The public frame loops run with the entire enclosing context as their parameter. A field
-- reader need not canonicalize its result, since correctness only involves successful decodes.

section Verification

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reads (f : α → β) : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧
    ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Tests (P : α → Prop) : Prop :=
  ∃ g : List Bool → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

private theorem readSelf : Reads (fun a : α => a) :=
  ⟨fun x => x, isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst, fun _ _ h => h⟩

private theorem readFirst {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun x a hx => (decode_pair_fields (he x a hx)).1⟩

private theorem readSecond {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun x a hx => (decode_pair_fields (he x a hx)).2⟩

private theorem readZero : Reads (fun _ : α => (0 : ℕ)) :=
  ⟨_, polyConst [], fun _ _ _ => rfl⟩

private theorem testAnd {P Q : α → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun a => P a ∧ Q a) := by
  obtain ⟨f, hf, ef⟩ := hp
  obtain ⟨g, hg, eg⟩ := hq
  exact ⟨_, combine Bool.and hf hg, fun x a h => by simp only [Bool.and_eq_true, ef x a h,
    eg x a h]⟩

private theorem testNot {P : α → Prop} (hp : Tests P) : Tests (fun a => ¬P a) := by
  obtain ⟨f, hf, ef⟩ := hp
  exact ⟨_, polyNotB hf, fun x a h => by simp [← ef x a h]⟩

private theorem testOr {P Q : α → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun a => P a ∨ Q a) := by
  obtain ⟨f, hf, ef⟩ := hp
  obtain ⟨g, hg, eg⟩ := hq
  exact ⟨_, combine Bool.or hf hg, fun x a h => by simp only [Bool.or_eq_true, ef x a h,
    eg x a h]⟩

private theorem testImp {P Q : α → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun a => P a → Q a) := by
  simpa only [imp_iff_not_or] using testOr (testNot hp) hq

private theorem testAll {L : α → List β} {P : α → β → Prop} (hl : Reads L)
    (hp : Tests (fun z : α × β => P z.1 z.2)) : Tests (fun a => ∀ b ∈ L a, P a b) := by
  classical
  obtain ⟨f, hf, ef⟩ := hl
  obtain ⟨g, hg, eg⟩ := hp
  refine ⟨_, polyAllF (P := fun x y => g (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hg)
    (isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst : IsPolyTime fun x : List Bool => x) hf,
    fun x a h => ?_⟩
  rw [allF_decode (Q := fun b => decide (P a b)) (ef x a h) (fun y b hy =>
    Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_iff]
      refine eg (delimit x ++ y) (a, b) ?_
      rw [bitDecode_prod_eq, undelimit_delimit]
      simp [h, hy]))]
  simp

private theorem testEx {L : α → List β} {P : α → β → Prop} (hl : Reads L)
    (hp : Tests (fun z : α × β => P z.1 z.2)) : Tests (fun a => ∃ b ∈ L a, P a b) := by
  simpa using testNot (testAll (P := fun a b => ¬P a b) hl (testNot hp))

private theorem testEq {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a = g a) := by
  obtain ⟨x, hx, ex⟩ := hf
  obtain ⟨y, hy, ey⟩ := hg
  exact ⟨_, polyNatEq hx hy, fun s a h => by
    simp only [decide_eq_true_eq, Option.some.inj (ex s a h), Option.some.inj (ey s a h)]⟩

private theorem testLt {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a < g a) := by
  obtain ⟨x, hx, ex⟩ := hf
  obtain ⟨y, hy, ey⟩ := hg
  exact ⟨_, polyNatLt hx hy, fun s a h => by
    simp only [decide_eq_true_eq, Option.some.inj (ex s a h), Option.some.inj (ey s a h)]⟩

private theorem testLe {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a ≤ g a) := by simpa using testNot (testLt hg hf)

private theorem testLen {L : α → List β} {f : α → ℕ} (hl : Reads L) (hf : Reads f) :
    Tests (fun a => (L a).length = f a) := by
  obtain ⟨x, hx, ex⟩ := hl
  obtain ⟨y, hy, ey⟩ := hf
  exact ⟨_, polyFrameCountEq hy hx, fun s a h => by
    simp only [frameCountEq_decode (ex s a h), Option.some.inj (ey s a h), decide_eq_true_eq]⟩

private theorem testBound {L : α → List β} {f : α → ℕ} (hl : Reads L) (hf : Reads f) :
    Tests (fun a => (L a).length ≤ f a) := by
  obtain ⟨x, hx, ex⟩ := hl
  obtain ⟨y, hy, ey⟩ := hf
  exact ⟨_, polyNotB (polyFrameLt hy hx), fun s a h => by
    simp [frameLt_decode (ex s a h), Option.some.inj (ey s a h)]⟩

/-- The split of the vertex count into operands and outputs, a sum `f a + g a = k a` of read
numbers, can be tested in polynomial time. -/
private theorem testSplit {f g k : α → ℕ} (hf : Reads f) (hg : Reads g) (hk : Reads k) :
    Tests (fun a => f a + g a = k a) := by
  obtain ⟨x, hx, ex⟩ := hf
  obtain ⟨y, hy, ey⟩ := hg
  obtain ⟨z, hz, ez⟩ := hk
  exact ⟨_, polyAddEq hx hy hz, fun s a h => by
    simp only [decide_eq_true_eq, Option.some.inj (ex s a h), Option.some.inj (ey s a h),
      Option.some.inj (ez s a h)]⟩

/-- Distinctness of a read list of numbers can be tested in polynomial time; the test compares
the numbers, not their possibly noncanonical encodings. -/
private theorem testNodupNat {L : α → List ℕ} (hl : Reads L) : Tests (fun a => (L a).Nodup) := by
  obtain ⟨f, hf, ef⟩ := hl
  exact ⟨_, BanksWinner.polyNodupRaw true hf, fun s a h => by
    simp only [BanksWinner.nodupRaw_nat (ef s a h), decide_eq_true_iff]⟩

/-- Distinctness of a read list of arcs can be tested in polynomial time; the test compares the
arcs, not their possibly noncanonical encodings. -/
private theorem testNodupArcs {L : α → List (ℕ × ℕ)} (hl : Reads L) :
    Tests (fun a => (L a).Nodup) := by
  obtain ⟨f, hf, ef⟩ := hl
  exact ⟨_, BanksWinner.polyNodupRaw false hf, fun s a h => by
    simp only [BanksWinner.nodupRaw_pair (ef s a h), decide_eq_true_iff]⟩

private abbrev Input := RegisterSufficiencyInstance × Cert

private theorem testDegree : Tests (fun x : Input => Degree x.1.2.1) := by
  unfold Degree
  repeat' first
    | apply testAll | apply testImp | apply testOr | apply testEq
    | apply readFirst | apply readSecond | exact readSelf

private theorem testRows : Tests (fun x : Input => RowsOK x.1.1 x.1.2.1 x.1.2.2 x.2.2.2.2) := by
  unfold RowsOK
  repeat' first
    | apply testAnd | apply testAll | apply testEx | apply testOr | apply testNot | apply testImp
    | apply testBound | apply testEq | apply testLt | apply testLe
    | apply readFirst | apply readSecond | exact readSelf

private theorem testCheck : Tests (fun x : Input => Check x.1 x.2) := by
  unfold Check
  repeat' first
    | exact testRows | exact testDegree | apply testAnd | apply testAll | apply testEx
    | apply testNodupNat | apply testNodupArcs | apply testLen | apply testSplit
    | apply testEq | apply testLt | apply testLe
    | apply readFirst | apply readSecond | exact readSelf | exact readZero

end Verification

/-! ### Certificate length and membership -/

private theorem short_bits {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)} {c : Cert}
    (hx : bitDecode x = some (n, E, K)) (hs : Short n E.length c) :
    (bitEncode c).length ≤ 64 * (x.length + 1) ^ 3 := by
  obtain ⟨d, f, D, R⟩ := c
  obtain ⟨hd, hf, hD, hD', hR, hR'⟩ := hs
  dsimp only at hd hf hD hD' hR hR'
  have hm := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length := by
    obtain ⟨a, b, rfl, ha, -⟩ := decoded_pair_parts hx
    have h := size_decodeNat_le a
    rw [show decodeNat a = n from Option.some.inj ha] at h
    rw [List.length_append, length_delimit]
    omega
  let B := 2 * x.length * (2 * x.length + 1)
  have small (L : List ℕ) (hl : L.length ≤ 2 * E.length) (hv : ∀ u ∈ L, u < n) :
      (bitEncode L).length ≤ B :=
    (list_nat_encode_length_le L x.length fun u hu =>
      (Nat.size_le_size (hv u hu).le).trans hn).trans (Nat.mul_le_mul_right _ (by omega))
  have bound (r : ℕ × ℕ × List ℕ) (hr : r ∈ R) :
      (bitEncode r).length ≤ 4 * x.length + 2 + B := by
    obtain ⟨u, t, L⟩ := r
    obtain ⟨hu, ht, hl, hv⟩ := hR' _ hr
    have h₁ : u.size ≤ x.length := (Nat.size_le_size hu.le).trans hn
    have h₂ : t.size ≤ x.length := (Nat.size_le_size ht.le).trans hn
    have h₃ := small L hl hv
    change (delimit (bitEncode u) ++ (delimit (bitEncode t) ++ bitEncode L)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have h₁ := (Nat.size_le_size hd).trans hn
  have h₂ := (Nat.size_le_size hf).trans hn
  have h₃ := small D hD hD'
  have h₄ := (length_encode_list_le R _ bound).trans
    (Nat.mul_le_mul_right _ (show R.length ≤ 2 * x.length by omega))
  change (delimit (bitEncode d) ++ (delimit (bitEncode f) ++
    (delimit (bitEncode D) ++ bitEncode R))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  unfold B at h₃ h₄
  nlinarith

/-- **REGISTER SUFFICIENCY (out-degree at most 2) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem registerSufficiencyOutDegreeTwo_mem_NP :
    registerSufficiencyOutDegreeTwoDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨g, hg, eg⟩ := testCheck
  have hi : PolyDecodable RegisterSufficiencyInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat)
  have hc : PolyDecodable Cert := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  -- The raw check is only used after checking both decodes.
  let V (q : List Bool × List Bool) := (bitDecode (α := RegisterSufficiencyInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && g (delimit q.1 ++ q.2)
  have hp : IsPolyTime V := by
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
      ((polyPack hx hw).comp hg))
    rintro ⟨x, w⟩
    rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, V]
  have hv (x w : List Bool) : V (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Check i c := by
    cases hx : bitDecode (α := RegisterSufficiencyInstance) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [V, hw]
      | some c =>
        have h : bitDecode (delimit x ++ w) = some (i, c) := by
          rw [bitDecode_prod_eq, undelimit_delimit]
          simp [hx, hw]
        simp [V, hx, hw, eg _ _ h]
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, V, hp, fun x => ?_⟩
  cases hx : bitDecode (α := RegisterSufficiencyInstance) x with
  | none => simp [registerSufficiencyOutDegreeTwoDec, hv, hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [registerSufficiencyOutDegreeTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hs⟩ := check_complete hw hf
      exact ⟨bitEncode c, by simpa using short_bits hx hs,
        (hv _ _).mpr ⟨_, _, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨i, c, hi, -, hc⟩ := (hv _ _).mp h
      rw [hx, Option.some.injEq] at hi
      exact check_sound (hi.symm ▸ hc : Check (n, E, K) c)

end MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwo
