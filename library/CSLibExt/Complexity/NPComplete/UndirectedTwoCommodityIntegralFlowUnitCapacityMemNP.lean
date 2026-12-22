/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacityDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Unit-capacity undirected two-commodity integral flow belongs to NP

A certificate lists the endpoints in input order and gives a row for every incident vertex
and both sinks. For each commodity a row lists the incoming and outgoing neighbours. At a
sink a padding list records the excess of incoming over outgoing flow in unary. Requiring
that the four neighbour lists together have no repetition enforces unit capacity. Opposite
ends of an edge must agree on its use. Isolated vertices need no space, even for a binary
vertex count. We require canonical codes only on the certificate, never on the input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacity

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polyFromRaw)

private abbrev Inst := UndirectedTwoCommodityIntegralFlowInstance
private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Edges := List (ℕ × ℕ)
private abbrev Port := List ℕ × List ℕ × List ℕ
private abbrev Row := ℕ × Port × Port
private abbrev Cert := Edges × List Row

private def linked (E : Edges) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

private def balance (st : Triple) (v : ℕ) (p : Port) : Prop :=
  (v = st.1 ∨ v = st.2.1 ∨ p.1.length = p.2.1.length) ∧
    (v = st.2.1 → p.1.length = (p.2.1 ++ p.2.2).length ∧ st.2.2 ≤ p.2.2.length)

private def neighbours (r : Row) : List ℕ :=
  r.2.1.1 ++ r.2.1.2.1 ++ r.2.2.1 ++ r.2.2.2.1

private def agrees (r s : Row) (p : Row → Port) : Prop :=
  s.1 ∈ (p r).2.1 ↔ r.1 ∈ (p s).1

private def covered (rs : List Row) (v : ℕ) : Prop := ∃ r ∈ rs, r.1 = v

private def valid (i : Inst) (c : Cert) : Prop :=
  c.1 = endpoints i ∧ UnitWellFormed i ∧
  covered c.2 i.2.2.1.2.1 ∧ covered c.2 i.2.2.2.2.1 ∧
  (∀ e ∈ c.1, covered c.2 e.1 ∧ covered c.2 e.2) ∧
  ∀ r ∈ c.2, r.1 < i.1 ∧ (neighbours r).Nodup ∧
    (∀ u ∈ neighbours r, linked c.1 r.1 u) ∧
    balance i.2.2.1 r.1 r.2.1 ∧ balance i.2.2.2 r.1 r.2.2 ∧
    ∀ s ∈ c.2, agrees r s (·.2.1) ∧ agrees r s (·.2.2)

/-! ### Interpreting a sparse table -/

open Classical in
private theorem cap_eq {i : Inst} (hw : UnitWellFormed i) (u v : ℕ) :
    capacity i u v = if linked (endpoints i) u v then 1 else 0 := by
  classical
  unfold capacity
  split <;> rename_i h
  · have hex : ∃ e ∈ i.2.1, ((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u)) := by
      simpa [linked, endpoints, List.mem_map, Prod.mk.injEq, or_and_right,
        exists_or, and_or_left] using h
    cases he : i.2.1.find? (fun e => decide ((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u))) with
    | none =>
      obtain ⟨e, hm, hp⟩ := hex
      simpa [hp] using List.find?_eq_none.mp he e hm
    | some e => simp [hw.2 e (List.mem_of_find?_eq_some he)]
  · have hn : ∀ e ∈ i.2.1, ¬ ((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u)) := by
      intro e he heq
      apply h
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (List.mem_map.mpr ⟨e, he, rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨e, he, rfl⟩)
    rw [List.find?_eq_none.mpr (fun e he => by simpa using hn e he)]
    rfl

private theorem ends_lt {i : Inst} (hw : UnitWellFormed i) {u v : ℕ}
    (h : linked (endpoints i) u v) : u < i.1 ∧ v < i.1 ∧ u ≠ v := by
  rcases h with h | h
  · obtain ⟨hu, hv, hn, -⟩ := hw.1.1.2 _ h
    exact ⟨hu, hv, hn⟩
  · obtain ⟨hv, hu, hn, -⟩ := hw.1.1.2 _ h
    exact ⟨hu, hv, Ne.symm hn⟩

private theorem sum_count {n : ℕ} (L : List ℕ) (hl : ∀ v ∈ L, v < n) :
    (∑ v : Fin n, (L.count v.val : ℝ)) = L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht := ih (fun v hv => hl v (by simp [hv]))
    have eq (v : Fin n) : ((a :: t).count v.val : ℝ) =
        (t.count v.val : ℝ) + if v = ⟨a, ha⟩ then 1 else 0 := by
      by_cases e : v.val = a
      · simp [Fin.ext_iff, e]
      · simp [Fin.ext_iff, e, Ne.symm e]
    simp only [eq, Finset.sum_add_distrib, ht, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]

private theorem count_neighbours (r : Row) (v : ℕ) :
    (neighbours r).count v = r.2.1.1.count v + r.2.1.2.1.count v + r.2.2.1.count v +
      r.2.2.2.1.count v := by simp [neighbours, List.count_append, add_assoc]

-- Missing rows represent isolated vertices and carry zero flow.
private def blank (v : ℕ) : Row := (v, ([], [], []), ([], [], []))

private theorem sound {i : Inst} {c : Cert} (h : valid i c) :
    UnitWellFormed i ∧ UndirectedTwoCommodityIntegralFlowFeasible i := by
  classical
  obtain ⟨E, rs⟩ := c
  obtain ⟨he, hw, ht, ht', hc, hr⟩ := h
  dsimp only at he hc hr ht ht'
  subst E
  have pick (v : Fin i.1) : ∃ r : Row, r.1 = v.val ∧
      (r ∈ rs ∨ (¬covered rs v.val ∧ r = blank v.val)) := by
    by_cases h : covered rs v.val
    · obtain ⟨r, hm, he⟩ := h
      exact ⟨r, he, .inl hm⟩
    · exact ⟨blank v.val, rfl, .inr ⟨h, rfl⟩⟩
  choose R hR hmem using pick
  have present (v : Fin i.1) (hv : covered rs v.val) : R v ∈ rs :=
    (hmem v).resolve_right (fun h => h.1 hv)
  have good (v : Fin i.1) : (neighbours (R v)).Nodup ∧
      (∀ u ∈ neighbours (R v), linked (endpoints i) v.val u) ∧
      balance i.2.2.1 v.val (R v).2.1 ∧ balance i.2.2.2 v.val (R v).2.2 := by
    rcases hmem v with hm | ⟨hn, hb⟩
    · obtain ⟨-, hd, hl, ha, hb, -⟩ := hr _ hm
      rw [hR] at hl ha hb
      exact ⟨hd, hl, ha, hb⟩
    · have h₁ : v.val ≠ i.2.2.1.2.1 := fun e => hn (e.symm ▸ ht)
      have h₂ : v.val ≠ i.2.2.2.2.1 := fun e => hn (e.symm ▸ ht')
      simp [hb, blank, neighbours, balance, h₁, h₂]
  have joint (u v : Fin i.1) : (neighbours (R u)).count v.val ≤ capacity i u v := by
    rw [cap_eq hw]
    split
    · exact List.nodup_iff_count_le_one.mp (good u).1 _
    · rename_i hn
      exact le_of_eq (List.count_eq_zero_of_not_mem (fun h => hn ((good u).2.1 _ h)))
  have both (u v : Fin i.1) (h : linked (endpoints i) u.val v.val) :
      R u ∈ rs ∧ R v ∈ rs := by
    rcases h with h | h
    · exact ⟨present u (hc _ h).1, present v (hc _ h).2⟩
    · exact ⟨present u (hc _ h).2, present v (hc _ h).1⟩
  have agree (u v : Fin i.1) :
      (R u).2.1.2.1.count v.val = (R v).2.1.1.count u.val ∧
      (R u).2.2.2.1.count v.val = (R v).2.2.1.count u.val := by
    have hu := joint u v
    have hv := joint v u
    rw [count_neighbours, cap_eq hw] at hu hv
    by_cases hl : linked (endpoints i) u.val v.val
    · obtain ⟨hm, hm'⟩ := both u v hl
      obtain ⟨h₁, h₂⟩ := (hr _ hm).2.2.2.2.2 _ hm'
      have hl' : linked (endpoints i) v.val u.val := Or.symm hl
      simp only [hl, hl', ↓reduceIte] at hu hv
      simp only [agrees, hR, ← List.count_pos_iff] at h₁ h₂
      omega
    · have hl' : ¬linked (endpoints i) v.val u.val := fun h => hl (Or.symm h)
      simp only [hl, ↓reduceIte] at hu
      simp only [hl', ↓reduceIte] at hv
      omega
  let flow (p : Row → Port) (u v : Fin i.1) := (p (R u)).2.1.count v.val
  have commod (p : Row → Port) (st : Triple) (hs : st.1 < i.1) (ht : st.2.1 < i.1)
      (hb : ∀ v : Fin i.1, balance st v.val (p (R v)))
      (ha : ∀ u v, flow p u v = (p (R v)).1.count u.val)
      (hin : ∀ u w, (p (R u)).1.count w + (p (R u)).2.1.count w ≤
        (neighbours (R u)).count w) : CommodityFlow i st (flow p) := by
    have lt (u : Fin i.1) (w : ℕ) (hw' : w ∈ (p (R u)).1 ∨ w ∈ (p (R u)).2.1) :
        w < i.1 := by
      apply (ends_lt hw ((good u).2.1 w ?_)).2.1
      simp only [← List.count_pos_iff] at hw' ⊢
      have := hin u w
      omega
    have inc (v : Fin i.1) : (∑ u, (flow p u v : ℝ)) = (p (R v)).1.length := by
      simp_rw [ha]
      exact sum_count _ fun w hw' => lt v w (.inl hw')
    have out (v : Fin i.1) : (∑ u, (flow p v u : ℝ)) = (p (R v)).2.1.length :=
      sum_count _ fun w hw' => lt v w (.inr hw')
    refine ⟨hs, ht, ⟨fun u v => by positivity, ?_, ?_⟩, ?_⟩
    · intro u v
      exact Nat.cast_le.mpr ((Nat.le_add_left _ _).trans ((hin u v.val).trans (joint u v)))
    · intro v hvs hvt
      rw [inc, out, ((hb v).1.resolve_left (fun e => hvs (Fin.ext e))).resolve_left
        (fun e => hvt (Fin.ext e))]
    · rw [inc, out, le_sub_iff_add_le]
      obtain ⟨heq, hle⟩ := (hb ⟨_, ht⟩).2 rfl
      rw [List.length_append] at heq
      exact_mod_cast (show st.2.2 + (p (R ⟨_, ht⟩)).2.1.length ≤ (p (R ⟨_, ht⟩)).1.length by omega)
  refine ⟨hw, flow (·.2.1), flow (·.2.2), ?_,
    commod (·.2.1) i.2.2.1 hw.1.2.2.1.1 hw.1.2.2.1.2.1 (fun v => (good v).2.2.1)
      (fun u v => (agree u v).1) ?_,
    commod (·.2.2) i.2.2.2 hw.1.2.2.2.1 hw.1.2.2.2.2.1 (fun v => (good v).2.2.2)
      (fun u v => (agree u v).2) ?_⟩
  · intro u v _
    dsimp [flow]
    rw [(agree v u).1, (agree v u).2]
    have := joint u v
    rw [count_neighbours] at this
    omega
  all_goals intro u w; rw [count_neighbours]; omega

/-! ### Constructing a short table -/

private def active (i : Inst) : List (Fin i.1) :=
  (List.finRange i.1).filter fun v => decide (v.val ∈
    i.2.2.1.2.1 :: i.2.2.2.2.1 :: (endpoints i).map Prod.fst ++ (endpoints i).map Prod.snd)

private theorem active_nodup (i : Inst) : (active i).Nodup := (List.nodup_finRange _).filter _

private theorem active_length (i : Inst) : (active i).length ≤ 2 * i.2.1.length + 2 := by
  let L := i.2.2.1.2.1 :: i.2.2.2.2.1 :: (endpoints i).map Prod.fst ++ (endpoints i).map Prod.snd
  have h : ((active i).map Fin.val).Subperm L := by
    apply ((active_nodup i).map Fin.val_injective).subperm
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact of_decide_eq_true (List.mem_filter.mp hu).2
  simpa [L, endpoints, two_mul, add_assoc] using h.length_le

private theorem active_of_link {i : Inst} {u : Fin i.1} {v : ℕ}
    (h : linked (endpoints i) u.val v) : u ∈ active i := by
  simp only [active, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_append, List.mem_cons]
  rcases h with h | h
  · exact .inl (.inr (.inr (List.mem_map.mpr ⟨_, h, rfl⟩)))
  · exact .inr (List.mem_map.mpr ⟨_, h, rfl⟩)

private def support {i : Inst} (g : Fin i.1 → ℕ) : List ℕ :=
  ((active i).filter fun v => decide (0 < g v)).map Fin.val

private theorem support_lt {i : Inst} {g : Fin i.1 → ℕ} {u : ℕ}
    (h : u ∈ support (i := i) g) : u < i.1 := by
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
  exact v.isLt

private def ports {i : Inst} (f : Fin i.1 → Fin i.1 → ℕ) (v : Fin i.1) : Port :=
  let a := support (i := i) (fun u => f u v)
  let b := support (i := i) (f v)
  (a, b, List.replicate (a.length - b.length) 0)

private theorem port_spec {i : Inst} (hw : UnitWellFormed i) {st : Triple}
    {f : Fin i.1 → Fin i.1 → ℕ} (hf : CommodityFlow i st f) (v : Fin i.1) :
    let p := ports (i := i) f v
    (∀ u : Fin i.1, p.1.count u.val = f u v) ∧
    (∀ u : Fin i.1, p.2.1.count u.val = f v u) ∧ balance st v.val p := by
  classical
  obtain ⟨hs, ht, ⟨-, hcap, hcons⟩, hnet⟩ := hf
  have hc (u w : Fin i.1) : f u w ≤ capacity i u w := Nat.cast_le.mp (hcap u w)
  have aux (g : Fin i.1 → ℕ) (hg : ∀ u, g u ≤ capacity i u v) (u : Fin i.1) :
      (support (i := i) g).count u.val = g u := by
    have hl := hg u
    rw [cap_eq hw] at hl
    by_cases hp : 0 < g u
    · have he : linked (endpoints i) u.val v.val := by split at hl <;> first | assumption | omega
      have hm : u.val ∈ support (i := i) g :=
        List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨active_of_link he, decide_eq_true hp⟩, rfl⟩
      have hd : (support (i := i) g).Nodup := ((active_nodup i).filter _).map Fin.val_injective
      rw [List.count_eq_one_of_mem hd hm]
      simp only [he, ↓reduceIte] at hl
      omega
    · have hn : u.val ∉ support (i := i) g := by
        intro h
        obtain ⟨w, hw', e⟩ := List.mem_map.mp h
        have : w = u := Fin.ext e
        subst w
        exact hp (of_decide_eq_true (List.mem_filter.mp hw').2)
      rw [List.count_eq_zero_of_not_mem hn]
      omega
  let p := ports (i := i) f v
  have ha : ∀ u : Fin i.1, p.1.count u.val = f u v := aux _ (fun u => hc u v)
  have hb : ∀ u : Fin i.1, p.2.1.count u.val = f v u := by
    apply aux
    intro u
    have h := hc v u
    rw [cap_eq hw] at h ⊢
    split at h <;> split <;> first | exact h | omega | grind [linked]
  have hin : (∑ u, (f u v : ℝ)) = p.1.length := by
    simp_rw [← ha]
    exact sum_count _ (fun _ h => support_lt (i := i) h)
  have hout : (∑ u, (f v u : ℝ)) = p.2.1.length := by
    simp_rw [← hb]
    exact sum_count _ (fun _ h => support_lt (i := i) h)
  refine ⟨ha, hb, ?_, ?_⟩
  · by_cases h : v.val = st.1
    · exact .inl h
    by_cases h' : v.val = st.2.1
    · exact .inr (.inl h')
    have he := hcons v (fun e => h (congrArg Fin.val e)) (fun e => h' (congrArg Fin.val e))
    exact .inr (.inr (Nat.cast_injective (R := ℝ) (hin.symm.trans (he.trans hout))))
  · intro hv
    have he : (⟨_, ht⟩ : Fin i.1) = v := Fin.ext hv.symm
    rw [he, hin, hout, le_sub_iff_add_le] at hnet
    have h : st.2.2 + p.2.1.length ≤ p.1.length := by exact_mod_cast hnet
    change p.1.length = (p.2.1 ++ p.2.2).length ∧ st.2.2 ≤ p.2.2.length
    have hp : p.2.2.length = p.1.length - p.2.1.length := List.length_replicate
    rw [List.length_append, hp]
    omega

private def table (i : Inst) (f g : Fin i.1 → Fin i.1 → ℕ) : Cert :=
  (endpoints i, (active i).map fun v => (v.val, ports (i := i) f v, ports (i := i) g v))

private theorem complete {i : Inst} (hw : UnitWellFormed i)
    {f g : Fin i.1 → Fin i.1 → ℕ} (hj : ∀ u v, (Graph i).Adj u v →
      f u v + f v u + g u v + g v u ≤ capacity i u v)
    (hf : CommodityFlow i i.2.2.1 f) (hg : CommodityFlow i i.2.2.2 g) : valid i (table i f g) := by
  classical
  let row := fun v : Fin i.1 => (v.val, ports (i := i) f v, ports (i := i) g v)
  have cov (v : Fin i.1) (h : v ∈ active i) : covered (table i f g).2 v.val :=
    ⟨row v, List.mem_map.mpr ⟨v, h, rfl⟩, rfl⟩
  refine ⟨rfl, hw, cov ⟨_, hw.1.2.2.1.2.1⟩ (by simp [active]),
    cov ⟨_, hw.1.2.2.2.2.1⟩ (by simp [active]), ?_, ?_⟩
  · intro e he
    obtain ⟨ha, hb, -⟩ := hw.1.1.2 e he
    exact ⟨cov ⟨_, ha⟩ (active_of_link (v := e.2) (.inl he)),
      cov ⟨_, hb⟩ (active_of_link (v := e.1) (.inr he))⟩
  intro r hr
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
  obtain ⟨ha, hb, h₁⟩ := port_spec hw hf v
  obtain ⟨hc, hd, h₂⟩ := port_spec hw hg v
  have bound (u : ℕ) (hu : u ∈ neighbours (row v)) :
      (neighbours (row v)).count u ≤ 1 ∧ linked (endpoints i) v.val u := by
    have hl : u < i.1 := by
      simp only [row, neighbours, ports, List.mem_append] at hu
      rcases hu with ((h | h) | h) | h <;> exact support_lt (i := i) h
    let w : Fin i.1 := ⟨u, hl⟩
    have eq : (neighbours (row v)).count u = f w v + f v w + g w v + g v w := by
      rw [count_neighbours]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (ha w) (hb w))
        (hc w)) (hd w)
    have he : linked (endpoints i) v.val u := by
      by_contra hn
      have hn' : ¬linked (endpoints i) w.val v.val := fun h => hn (Or.symm h)
      have zero {st : Triple} {a : Fin i.1 → Fin i.1 → ℕ} (h : CommodityFlow i st a)
          (x y : Fin i.1) (hxy : ¬linked (endpoints i) x.val y.val) : a x y = 0 := by
        obtain ⟨_, _, ⟨-, hcap, -⟩, -⟩ := h
        have hle : a x y ≤ capacity i x y := Nat.cast_le.mp (hcap x y)
        simpa [cap_eq hw, hxy] using hle
      have := List.count_pos_iff.mpr hu
      rw [zero hf w v hn', zero hf v w hn, zero hg w v hn', zero hg v w hn] at eq
      omega
    have hj' := hj v w ⟨fun h => (ends_lt hw he).2.2 (congrArg Fin.val h), he⟩
    rw [cap_eq hw] at hj'
    have he' : linked (endpoints i) v.val w.val := he
    simp only [he', ↓reduceIte] at hj'
    exact ⟨by omega, he⟩
  refine ⟨v.isLt, List.nodup_iff_count_le_one.mpr (fun u => ?_), fun u hu => (bound u hu).2,
    h₁, h₂, ?_⟩
  · by_cases h : u ∈ neighbours (row v)
    · exact (bound u h).1
    · exact (List.count_eq_zero_of_not_mem h).le.trans (by decide)
  · intro s hs
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hs
    simp only [agrees, ← List.count_pos_iff, hb w, hd w, (port_spec hw hf w).1 v,
      (port_spec hw hg w).1 v, iff_self, and_self]

private theorem pair_bits {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)

private theorem short {i : Inst} {x : List Bool} (hx : bitDecode x = some i)
    (hw : UnitWellFormed i) (f g : Fin i.1 → Fin i.1 → ℕ) :
    (bitEncode (table i f g)).length ≤ 512 * (x.length + 1) ^ 3 := by
  let N := x.length + 1
  obtain ⟨u, y, ex, hu, hy⟩ := decoded_pair_parts hx
  obtain ⟨e, z, ey, he, -⟩ := decoded_pair_parts hy
  have hs : i.1.size ≤ N := by
    have eu : decodeNat u = i.1 := Option.some.inj hu
    have := size_decodeNat_le u
    unfold N
    rw [← eu, ex, List.length_append, length_delimit]
    omega
  have hm : i.2.1.length + 1 ≤ N := by
    have hlen : i.2.1.length ≤ e.length := decoded_list_length_le he
    unfold N
    rw [ex, ey, List.length_append, List.length_append, length_delimit, length_delimit]
    omega
  have hv : (active i).length ≤ 2 * N := by have := active_length i; omega
  have hE : (bitEncode (endpoints i)).length ≤ N * (2 * (3 * N + 1) + 1) := by
    refine (length_encode_list_le _ (3 * N + 1) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro a ha
      obtain ⟨h₁, h₂, -⟩ := hw.1.1.2 a ha
      have := Nat.size_le_size h₁.le
      have := Nat.size_le_size h₂.le
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    · simp only [endpoints, List.length_map]; omega
  let B := 2 * N * (2 * N + 1)
  have hL (L : List ℕ) (hl : L.length ≤ (active i).length) (hb : ∀ v ∈ L, v ≤ i.1) :
      (bitEncode L).length ≤ B := by
    exact (list_nat_encode_length_le L N (fun v h => (Nat.size_le_size (hb v h)).trans hs)).trans
      (Nat.mul_le_mul_right _ (hl.trans hv))
  have hp (a : Fin i.1 → Fin i.1 → ℕ) (v : Fin i.1) :
      (bitEncode (ports (i := i) a v)).length ≤ 5 * B + 2 := by
    have len (b : Fin i.1 → ℕ) : (support (i := i) b).length ≤ (active i).length := by
      rw [support, List.length_map]
      exact List.length_filter_le _ _
    have h (b : Fin i.1 → ℕ) := hL _ (len b) (fun _ hm' => (support_lt (i := i) hm').le)
    have h₁ := h (a · v)
    have h₂ := h (a v)
    have h₃ := hL (ports (i := i) a v).2.2
      (by simp only [ports, List.length_replicate]; exact (Nat.sub_le _ _).trans (len _))
      (by intro w hw'; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw'; exact Nat.zero_le _)
    simp only [ports, pair_bits] at h₃ ⊢
    omega
  have hr : (bitEncode (table i f g).2).length ≤ 2 * N * (2 * (2 * N + 15 * B + 8) + 1) := by
    refine (length_encode_list_le _ (2 * N + 15 * B + 8) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro r hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      have := hp f v
      have := hp g v
      have := Nat.size_le_size v.isLt.le
      have hv' : (bitEncode v.val).length = v.val.size := BinaryNatEncoding.length_encodeNat _
      simp only [pair_bits, hv']
      omega
    · simpa only [table, List.length_map] using hv
  change (bitEncode ((endpoints i), (table i f g).2)).length ≤ 512 * N ^ 3
  rw [pair_bits]
  have hn : 1 ≤ N := Nat.succ_pos _
  unfold B at hr
  have h₂ : N ≤ N ^ 2 := by nlinarith
  have h₃ : N ^ 2 ≤ N ^ 3 := by nlinarith
  nlinarith

/-! ### Checking codes

An input may use either spelling of a binary natural accepted by the total decoder.
For a witness we can insist on the spelling produced by the encoder. Then a multiplicity
check on the actual frames suffices to check distinctness of decoded labels and pairs.
-/

private abbrev Bits := List Bool

private def Canonical (α : Type) [BitstringEncoding α] : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ x, t x = true ↔ ∃ a : α, x = bitEncode a

private theorem identity_poly : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode

private theorem canonical_nat : Canonical ℕ := by
  let last := scan (fun (_ b : Bool) => (b, ([] : Bits))) (fun b => [b])
  have eq (x : Bits) (b : Bool) : last b x = [x.getLast?.getD b] := by
    induction x generalizing b with
    | nil => rfl
    | cons a t ih =>
      change [] ++ last a t = _
      rw [ih]
      cases t with
      | nil => rfl
      | cons c t =>
        simp only [List.nil_append, List.getLast?_cons_cons]
        cases h : (c :: t).getLast? with
        | none => simp at h
        | some => rfl
  refine ⟨fun x => (last true x).headD false, polyHead (polyScan _ _ _), fun x => ?_⟩
  have he : (last true x).headD false = true ↔ Cslib.Complexity.FramedCNF.normalizeNat x = x := by
    rw [eq]
    cases h : x.getLast? with
    | none => simp [Cslib.Complexity.FramedCNF.normalizeNat, h]
    | some b => cases b <;> simp [Cslib.Complexity.FramedCNF.normalizeNat, h]
  rw [he]
  constructor
  · intro h
    exact ⟨decodeNat x, h.symm.trans (Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode x)⟩
  · rintro ⟨n, rfl⟩
    exact Cslib.Complexity.FramedCNF.normalizeNat_encodeNat n

section
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem Canonical.prod (ha : Canonical α) (hb : Canonical β) : Canonical (α × β) := by
  obtain ⟨f, hf, ef⟩ := ha
  obtain ⟨g, hg, eg⟩ := hb
  refine ⟨fun x => (undelimit x).isSome && (f (firstFrame x) && g (afterFrame x)),
    combine Bool.and polyUndelimitIsSome
      (combine Bool.and (polyFirstFrame.comp hf) (polyAfterFrame.comp hg)), fun x => ?_⟩
  simp only [Bool.and_eq_true, ef, eg]
  constructor
  · rintro ⟨hu, ⟨a, ha⟩, b, hb⟩
    obtain ⟨⟨u, v⟩, huv⟩ := Option.isSome_iff_exists.mp hu
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp huv, firstFrame_delimit] at ha
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp huv, afterFrame_delimit] at hb
    exact ⟨(a, b), by rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp huv, ha, hb]; rfl⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    change (undelimit (delimit (bitEncode a) ++ bitEncode b)).isSome = true ∧ _
    refine ⟨by simp, ⟨a, firstFrame_delimit _ _⟩, b, afterFrame_delimit _ _⟩

private theorem Canonical.list (h : Canonical α) : Canonical (List α) := by
  obtain ⟨f, hf, ef⟩ := h
  refine ⟨allF (fun _ => f) [], polyAllF (polyAfterFrame.comp hf) (polyConst []) identity_poly,
    fun x => ?_⟩
  constructor
  · intro hx
    unfold allF at hx
    cases hu : undelimitBlocks x with
    | none => simp [hu] at hx
    | some bs =>
      simp only [hu, List.all_eq_true, ef] at hx
      have hmap : ∃ as : List α, bs = as.map bitEncode := by
        clear hu
        induction bs with
        | nil => exact ⟨[], rfl⟩
        | cons b bs ih =>
          obtain ⟨a, rfl⟩ := hx b (by simp)
          obtain ⟨as, rfl⟩ := ih (fun v hv => hx v (by simp [hv]))
          exact ⟨a :: as, rfl⟩
      obtain ⟨as, rfl⟩ := hmap
      exact ⟨as, blocks_decode_sound hu⟩
  · rintro ⟨as, rfl⟩
    change allF _ _ ((as.map bitEncode).map delimit).flatten = true
    simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true, ef]
    exact fun b h => (List.mem_map.mp h).imp fun _ h' => h'.2.symm

private theorem unique_codes (as : List α) :
    FrameCount.countCheck false (bitEncode as) [true, true] = true ↔ as.Nodup := by
  classical
  let bs := as.map bitEncode
  change FrameCount.countCheck false (bs.map delimit).flatten _ = true ↔ _
  have inj : Function.Injective (bitEncode (α := α)) := fun a b h => by
    simpa using congrArg (bitDecode (α := α)) h
  rw [← List.nodup_map_iff inj]
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true,
    List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
    List.nodup_iff_count_le_one]
  constructor
  · intro h b
    by_cases hm : b ∈ bs
    · exact Nat.le_of_lt_succ (lt_of_not_ge (h b hm))
    · exact (List.count_eq_zero_of_not_mem hm).le.trans (by decide)
  · exact fun h b _ => not_le.mpr (Nat.lt_succ_of_le (h b))

end

/-! ### Compiling the tests on a row

`R x a` describes the data available to a check at the raw string `x`. A `Field` reads a
decodable field; a `Code` produces its exact encoding. The context of a loop body adds the
current frame to the old context. Each rule constructs a polynomial-time machine on *all*
strings, proving its specification only where the context is valid.
-/

private def Field {γ α : Type} [BitstringEncoding α] (R : Bits → γ → Prop) (f : γ → α) : Prop :=
  ∃ t : Bits → Bits, IsPolyTime t ∧ ∀ x a, R x a → bitDecode (t x) = some (f a)

private def Code {γ α : Type} [BitstringEncoding α] (R : Bits → γ → Prop) (f : γ → α) : Prop :=
  ∃ t : Bits → Bits, IsPolyTime t ∧ ∀ x a, R x a → t x = bitEncode (f a)

private def Test {γ : Type} (R : Bits → γ → Prop) (P : γ → Prop) : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ x a, R x a → (t x = true ↔ P a)

private def extend {γ : Type} (R : Bits → γ → Prop) (α : Type) [BitstringEncoding α]
    (x : Bits) (a : γ × α) : Prop := R (firstFrame x) a.1 ∧ afterFrame x = bitEncode a.2

section
variable {γ α β : Type} [BitstringEncoding α] [BitstringEncoding β] {R : Bits → γ → Prop}
  {P Q : γ → Prop}

private theorem Test.and (h : Test R P) (k : Test R Q) : Test R (fun a => P a ∧ Q a) := by
  obtain ⟨t, ht, et⟩ := h
  obtain ⟨u, hu, eu⟩ := k
  exact ⟨_, combine Bool.and ht hu, fun x a e =>
    by simp only [Bool.and_eq_true, et x a e, eu x a e]⟩

private theorem Test.or (h : Test R P) (k : Test R Q) : Test R (fun a => P a ∨ Q a) := by
  obtain ⟨t, ht, et⟩ := h
  obtain ⟨u, hu, eu⟩ := k
  exact ⟨_, combine Bool.or ht hu, fun x a e => by simp only [Bool.or_eq_true, et x a e, eu x a e]⟩

private theorem Test.not (h : Test R P) : Test R (fun a => ¬P a) := by
  obtain ⟨t, ht, et⟩ := h
  exact ⟨_, polyNotB ht, fun x a e => by simp [← et x a e]⟩

private theorem Test.imp (h : Test R P) (k : Test R Q) : Test R (fun a => P a → Q a) := by
  simpa only [imp_iff_not_or] using h.not.or k

private theorem Test.iff (h : Test R P) (k : Test R Q) : Test R (fun a => P a ↔ Q a) := by
  simpa only [iff_iff_implies_and_implies] using (h.imp k).and (k.imp h)

private theorem Code.field {f : γ → α} (h : Code R f) : Field R f := by
  obtain ⟨t, ht, et⟩ := h
  exact ⟨t, ht, fun x a e => by rw [et x a e, bitDecode_bitEncode]⟩

private theorem Field.fst {f : γ → α × β} (h : Field R f) : Field R (fun a => (f a).1) := by
  obtain ⟨t, ht, et⟩ := h
  exact ⟨_, ht.comp polyFirstFrame, fun x a e => (decode_pair_fields (et x a e)).1⟩

private theorem Field.snd {f : γ → α × β} (h : Field R f) : Field R (fun a => (f a).2) := by
  obtain ⟨t, ht, et⟩ := h
  exact ⟨_, ht.comp polyAfterFrame, fun x a e => (decode_pair_fields (et x a e)).2⟩

private theorem Code.fst {f : γ → α × β} (h : Code R f) : Code R (fun a => (f a).1) := by
  obtain ⟨t, ht, et⟩ := h
  refine ⟨_, ht.comp polyFirstFrame, fun x a e => ?_⟩
  rw [Function.comp_apply, et x a e]
  exact firstFrame_delimit _ _

private theorem Code.snd {f : γ → α × β} (h : Code R f) : Code R (fun a => (f a).2) := by
  obtain ⟨t, ht, et⟩ := h
  refine ⟨_, ht.comp polyAfterFrame, fun x a e => ?_⟩
  rw [Function.comp_apply, et x a e]
  exact afterFrame_delimit _ _

private theorem Code.outer {f : γ → α} (h : Code R f) (β : Type) [BitstringEncoding β] :
    Code (extend R β) (fun a => f a.1) := by
  obtain ⟨t, ht, et⟩ := h
  exact ⟨_, polyFirstFrame.comp ht, fun _ _ e => et _ _ e.1⟩

private theorem Field.outer {f : γ → α} (h : Field R f) (β : Type) [BitstringEncoding β] :
    Field (extend R β) (fun a => f a.1) := by
  obtain ⟨t, ht, et⟩ := h
  exact ⟨_, polyFirstFrame.comp ht, fun _ _ e => et _ _ e.1⟩

private theorem current (R : Bits → γ → Prop) (α : Type) [BitstringEncoding α] :
    Code (extend R α) Prod.snd := ⟨_, polyAfterFrame, fun _ _ e => e.2⟩

private theorem Field.const (R : Bits → γ → Prop) (n : ℕ) : Field R (fun _ => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Field.eq {f g : γ → ℕ} (h : Field R f) (k : Field R g) :
    Test R (fun a => f a = g a) := by
  obtain ⟨t, ht, et⟩ := h
  obtain ⟨u, hu, eu⟩ := k
  refine ⟨_, polyNatEq ht hu, fun x a e => ?_⟩
  have h₁ : decodeNat (t x) = f a := Option.some.inj (et x a e)
  have h₂ : decodeNat (u x) = g a := Option.some.inj (eu x a e)
  simp [h₁, h₂]

private theorem Field.lt {f g : γ → ℕ} (h : Field R f) (k : Field R g) :
    Test R (fun a => f a < g a) := by
  obtain ⟨t, ht, et⟩ := h
  obtain ⟨u, hu, eu⟩ := k
  refine ⟨_, polyNatLt ht hu, fun x a e => ?_⟩
  have h₁ : decodeNat (t x) = f a := Option.some.inj (et x a e)
  have h₂ : decodeNat (u x) = g a := Option.some.inj (eu x a e)
  simp [h₁, h₂]

private theorem Code.append {f g : γ → List α} (h : Code R f) (k : Code R g) :
    Code R (fun a => f a ++ g a) := by
  obtain ⟨t, ht, et⟩ := h
  obtain ⟨u, hu, eu⟩ := k
  refine ⟨_, polyAppend ht hu, fun x a e => ?_⟩
  rw [et x a e, eu x a e]
  change (((f a).map bitEncode).map delimit).flatten ++
      (((g a).map bitEncode).map delimit).flatten =
    (((f a ++ g a).map bitEncode).map delimit).flatten
  simp

private theorem Code.nodup {f : γ → List α} (h : Code R f) :
    Test R (fun a => (f a).Nodup) := by
  obtain ⟨t, ht, et⟩ := h
  refine ⟨fun x => FrameCount.countCheck false (t x) [true, true],
    (polyPair ht (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false),
    fun x a e => ?_⟩
  dsimp only
  rw [et x a e, unique_codes]

private theorem Code.all {f : γ → List α} {p : γ × α → Prop} (h : Code R f)
    (k : Test (extend R α) p) : Test R (fun a => ∀ b ∈ f a, p (a, b)) := by
  obtain ⟨t, ht, et⟩ := h
  obtain ⟨u, hu, eu⟩ := k
  refine ⟨fun x => allF (fun c b => u (delimit c ++ b)) x (t x),
    polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp hu) identity_poly ht,
    fun x a e => ?_⟩
  dsimp only
  rw [et x a e]
  change allF _ _ (((f a).map bitEncode).map delimit).flatten = true ↔ _
  simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true, List.forall_mem_map]
  exact forall_congr' fun b => forall_congr' fun _ => eu _ (a, b)
    (by simp [extend, e])

private theorem Code.some {f : γ → List α} {p : γ × α → Prop} (h : Code R f)
    (k : Test (extend R α) p) : Test R (fun a => ∃ b ∈ f a, p (a, b)) := by
  simpa using (h.all k.not).not

private theorem Code.sameLength {f g : γ → List α} (h : Code R f) (k : Code R g) :
    Test R (fun a => (f a).length = (g a).length) := by
  obtain ⟨t, ht, et⟩ := h.field
  obtain ⟨u, hu, eu⟩ := k.field
  refine ⟨fun x => all2 (fun _ _ _ => true) [] (t x) (u x),
    polyAll2 (P := fun _ _ _ => true) ?_ (polyConst []) ht hu, fun x a e => ?_⟩
  · simpa using polyHead (polyConst [true])
  · dsimp only
    rw [all2_decode (P := fun _ _ _ => true) (Q := fun _ _ => true)
      (et x a e) (eu x a e) (fun _ _ _ _ _ _ => rfl)]
    simp

private theorem Field.leLength {f : γ → ℕ} {g : γ → List α} (h : Field R f) (k : Code R g) :
    Test R (fun a => f a ≤ (g a).length) := by
  obtain ⟨t, ht, et⟩ := h
  obtain ⟨u, hu, eu⟩ := k.field
  refine ⟨_, combine Bool.or (polyFrameLt ht hu) (polyFrameCountEq ht hu), fun x a e => ?_⟩
  have he : decodeNat (t x) = f a := Option.some.inj (et x a e)
  simp only [frameLt_decode (eu x a e), frameCountEq_decode (eu x a e), he,
    Bool.or_eq_true, decide_eq_true_eq]
  omega

end

/-! ### The actual verifier -/

private def matchesEdge (e p : Bits) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame p)) &&
    (decide (decodeNat (firstFrame (afterFrame e)) = decodeNat (afterFrame p)) &&
      decide (decodeNat (afterFrame (afterFrame e)) = decodeNat (bitEncode (1 : ℕ))))

private theorem matchesEdge_spec {e p : Bits} {t : Triple} {a : ℕ × ℕ}
    (he : bitDecode e = some t) (hp : bitDecode p = some a) :
    matchesEdge e p = decide (t.1 = a.1 ∧ t.2.1 = a.2 ∧ t.2.2 = 1) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  obtain ⟨h₅, h₆⟩ := decode_pair_fields hp
  change some (decodeNat _) = _ at h₁ h₃ h₄ h₅ h₆
  have one : decodeNat (bitEncode (1 : ℕ)) = 1 := Option.some.inj (bitDecode_bitEncode (1 : ℕ))
  rw [Bool.eq_iff_iff]
  simp only [matchesEdge, Option.some.inj h₁, Option.some.inj h₃, Option.some.inj h₄,
    Option.some.inj h₅, Option.some.inj h₆, one, Bool.and_eq_true, decide_eq_true_eq]

private theorem edge_zip (ts : List Triple) (es : Edges) :
    (decide (ts.length = es.length) && (ts.zip es).all fun p =>
      decide (p.1.1 = p.2.1 ∧ p.1.2.1 = p.2.2 ∧ p.1.2.2 = 1)) = true ↔
      es = ts.map (fun e => (e.1, e.2.1)) ∧ ∀ e ∈ ts, e.2.2 = 1 := by
  induction ts generalizing es with
  | nil => cases es <;> simp
  | cons t ts ih =>
    cases es with
    | nil => simp
    | cons a es =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ih
      simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.cons.injEq, List.forall_mem_cons]
      rw [Prod.ext_iff (x := a)]
      dsimp only
      constructor
      · rintro ⟨hl, ⟨h₁, h₂, h₃⟩, hz⟩
        obtain ⟨he, hc⟩ := (ih es).mp ⟨hl, hz⟩
        exact ⟨⟨⟨h₁.symm, h₂.symm⟩, he⟩, h₃, hc⟩
      · rintro ⟨⟨⟨h₁, h₂⟩, he⟩, h₃, hc⟩
        obtain ⟨hl, hz⟩ := (ih es).mpr ⟨he, hc⟩
        exact ⟨hl, ⟨h₁.symm, h₂.symm, h₃⟩, hz⟩

section
variable {γ : Type} {R : Bits → γ → Prop}

private theorem testEdges {ts : γ → List Triple} {es : γ → Edges}
    (ht : Field R ts) (he : Code R es) :
    Test R (fun a => es a = (ts a).map (fun e => (e.1, e.2.1)) ∧ ∀ e ∈ ts a, e.2.2 = 1) := by
  obtain ⟨t, ht, et⟩ := ht
  obtain ⟨u, hu, eu⟩ := he.field
  have h := polyAfterFrame.comp polyFirstFrame
  have k := polyAfterFrame.comp polyAfterFrame
  have hp : IsPolyTime fun x =>
      matchesEdge (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) :=
    combine Bool.and (polyNatEq (h.comp polyFirstFrame) (k.comp polyFirstFrame))
      (combine Bool.and (polyNatEq (h.comp (polyAfterFrame.comp polyFirstFrame))
        (k.comp polyAfterFrame)) (polyNatEq (h.comp k) (polyConst (bitEncode (1 : ℕ)))))
  refine ⟨_, polyAll2 (P := fun _ => matchesEdge) hp (polyConst []) ht hu, fun x a e => ?_⟩
  rw [all2_decode (P := fun _ => matchesEdge)
    (Q := fun t p => decide (t.1 = p.1 ∧ t.2.1 = p.2 ∧ t.2.2 = 1))
    (et x a e) (eu x a e) (fun _ _ _ _ => matchesEdge_spec)]
  exact edge_zip _ _

private theorem testMem {v : γ → ℕ} {l : γ → List ℕ} (hv : Code R v) (hl : Code R l) :
    Test R (fun a => v a ∈ l a) := by
  simpa using hl.some ((current R ℕ).field.eq (hv.outer ℕ).field)

private theorem testPair {u v : γ → ℕ} {l : γ → Edges} (hu : Code R u) (hv : Code R v)
    (hl : Code R l) : Test R (fun a => (u a, v a) ∈ l a) := by
  have p := current R (ℕ × ℕ)
  have h := hl.some ((p.fst.field.eq (hu.outer _).field).and (p.snd.field.eq (hv.outer _).field))
  obtain ⟨t, ht, et⟩ := h
  refine ⟨t, ht, fun x a e => ?_⟩
  rw [et x a e]
  constructor
  · rintro ⟨b, hb, h₁, h₂⟩
    exact (show b = (u a, v a) from Prod.ext h₁ h₂) ▸ hb
  · exact fun h => ⟨_, h, rfl, rfl⟩

private theorem testCovered {rs : γ → List Row} {v : γ → ℕ} (hr : Code R rs) (hv : Field R v) :
    Test R (fun a => covered (rs a) (v a)) :=
  hr.some ((current R Row).fst.field.eq (hv.outer Row))

private theorem testBalance {st : γ → Triple} {v : γ → ℕ} {p : γ → Port}
    (hs : Field R st) (hv : Code R v) (hp : Code R p) :
    Test R (fun a => balance (st a) (v a) (p a)) := by
  have ht := hv.field.eq hs.snd.fst
  exact ((hv.field.eq hs.fst).or (ht.or (hp.fst.sameLength hp.snd.fst))).and
    (ht.imp ((hp.fst.sameLength (hp.snd.fst.append hp.snd.snd)).and
      (hs.snd.snd.leLength hp.snd.snd)))

private theorem testRows {i : γ → Inst} {c : γ → Cert} (hi : Field R i) (hc : Code R c) :
    Test R (fun a => ∀ r ∈ (c a).2, r.1 < (i a).1 ∧ (neighbours r).Nodup ∧
      (∀ u ∈ neighbours r, linked (c a).1 r.1 u) ∧
      balance (i a).2.2.1 r.1 r.2.1 ∧ balance (i a).2.2.2 r.1 r.2.2 ∧
      ∀ s ∈ (c a).2, agrees r s (·.2.1) ∧ agrees r s (·.2.2)) := by
  have r := current R Row
  have ns := ((r.snd.fst.fst.append r.snd.fst.snd.fst).append r.snd.snd.fst).append
    r.snd.snd.snd.fst
  have u := current (extend R Row) ℕ
  have v := r.fst.outer ℕ
  have es := (hc.fst.outer Row).outer ℕ
  have edges := ns.all ((testPair v u es).or (testPair u v es))
  have s := current (extend R Row) Row
  have t := r.outer Row
  have ok := (hc.snd.outer Row).all
    (((testMem s.fst t.snd.fst.snd.fst).iff (testMem t.fst s.snd.fst.fst)).and
      ((testMem s.fst t.snd.snd.snd.fst).iff (testMem t.fst s.snd.snd.fst)))
  have st := hi.snd.snd.outer Row
  exact hc.snd.all ((r.fst.field.lt (hi.fst.outer Row)).and (ns.nodup.and (edges.and
    ((testBalance st.fst r.fst r.snd.fst).and ((testBalance st.snd r.fst r.snd.snd).and ok)))))

private theorem testTerminal {n : γ → ℕ} {st : γ → Triple} (hn : Field R n) (hs : Field R st) :
    Test R (fun a => (st a).1 < n a ∧ (st a).2.1 < n a ∧ 0 < (st a).2.2) :=
  (hs.fst.lt hn).and ((hs.snd.fst.lt hn).and ((Field.const R 0).lt hs.snd.snd))

private theorem testValid {i : γ → Inst} {c : γ → Cert} (hi : Field R i) (hc : Code R c) :
    Test R (fun a => valid (i a) (c a)) := by
  have e := current R (ℕ × ℕ)
  have n := hi.fst.outer (ℕ × ℕ)
  have es := hc.fst.outer (ℕ × ℕ)
  have rs := hc.snd.outer (ℕ × ℕ)
  have edges := hc.fst.all ((e.fst.field.lt n).and ((e.snd.field.lt n).and
    ((e.fst.field.eq e.snd.field).not.and (testPair e.snd e.fst es).not)))
  have cover := hc.fst.all ((testCovered rs e.fst.field).and (testCovered rs e.snd.field))
  have s := hi.snd.snd.fst
  have t := hi.snd.snd.snd
  have h := (testEdges hi.snd.fst hc.fst).and ((hc.fst.nodup.and edges).and
    (((testTerminal hi.fst s).and (testTerminal hi.fst t)).and
      ((testCovered hc.snd s.snd.fst).and ((testCovered hc.snd t.snd.fst).and
        (cover.and (testRows hi hc))))))
  obtain ⟨f, hf, he⟩ := h
  refine ⟨f, hf, fun x a ha => ?_⟩
  rw [he x a ha]
  change ((c a).1 = endpoints (i a) ∧ _) ∧ _ ↔ valid (i a) (c a)
  unfold valid UnitWellFormed WellFormed
  constructor
  · rintro ⟨⟨eq, cap⟩, ⟨nd, ed⟩, st, rest⟩
    dsimp only at ed
    rw [eq] at nd ed
    exact ⟨eq, ⟨⟨⟨nd, ed⟩, fun e h => by rw [cap e h]; decide, st⟩, cap⟩, rest⟩
  · rintro ⟨eq, ⟨⟨⟨nd, ed⟩, -, st⟩, cap⟩, rest⟩
    exact ⟨⟨eq, cap⟩, by dsimp only; rw [eq]; exact ⟨nd, ed⟩, st, rest⟩

end

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w,
    V (x, w) = true ↔ ∃ (i : Inst) (c : Cert),
      bitDecode x = some i ∧ w = bitEncode c ∧ valid i c := by
  let R := fun x (q : Inst × Cert) => bitDecode (firstFrame x) = some q.1 ∧
    afterFrame x = bitEncode q.2
  have hi : Field R Prod.fst := ⟨_, polyFirstFrame, fun _ _ h => h.1⟩
  have hc : Code R Prod.snd := ⟨_, polyAfterFrame, fun _ _ h => h.2⟩
  obtain ⟨check, hcheck, spec⟩ := testValid hi hc
  have triple := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have dec : PolyDecodable Inst := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list triple) (polyDecodable_prod triple triple))
  have l := canonical_nat.list
  have port := l.prod (l.prod l)
  have canon : Canonical Cert := (canonical_nat.prod canonical_nat).list.prod
    (canonical_nat.prod (port.prod port)).list
  obtain ⟨ok, hok, eok⟩ := canon
  let V := fun q : Bits × Bits => (bitDecode (α := Inst) q.1).isSome &&
    (ok q.2 && check (delimit q.1 ++ q.2))
  refine ⟨V, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    refine polyFromRaw (combine Bool.and (dec _ hx)
      (combine Bool.and (hw.comp hok) ((polyPack hx hw).comp hcheck))) ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, V]
  · simp only [V, Bool.and_eq_true, Option.isSome_iff_exists, eok]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨c, rfl⟩, h⟩
      exact ⟨i, c, hi, rfl, (spec _ (i, c) (by simp [R, hi])).mp h⟩
    · rintro ⟨i, c, hi, rfl, h⟩
      exact ⟨⟨i, hi⟩, ⟨c, rfl⟩, (spec _ (i, c) (by simp [R, hi])).mpr h⟩

/-- **UNDIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP when every capacity is `1`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem undirectedTwoCommodityIntegralFlowUnitCapacity_mem_NP :
    unitCapacityDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hv, spec⟩ := verifier
  refine ⟨Polynomial.C 512 * (Polynomial.X + 1) ^ 3, V, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [unitCapacityDec, hx, spec]
  | some i =>
    simp only [unitCapacityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, f, g, hj, hf, hg⟩
      exact ⟨bitEncode (table i f g), by simpa using short hx hw f g,
        (spec _ _).mpr ⟨i, _, hx, rfl, complete hw hj hf hg⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨j, c, hj, -, hc⟩ := (spec x w).mp h
      cases Option.some.inj (hj.symm.trans hx)
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacity
