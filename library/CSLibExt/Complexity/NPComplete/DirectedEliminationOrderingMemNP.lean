/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedEliminationOrderingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Cslib.Foundations.Data.List.IsChainFromTo
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fintype

/-!
# DIRECTED ELIMINATION ORDERING belongs to NP

A yes-instance has a certificate of at most `64 * (|x| + 1)^3` bits consisting of ranks on
input arc endpoints and a list of at most `K` extra arcs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedEliminationOrdering

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section Paths

variable {n : ℕ} {G : Digraph (Fin n)} {f : Fin n → Fin n} {u w v : Fin n}

/-- A shortcut-closed relation containing the arcs contains every fill path. -/
private theorem propagate (hf : Function.Injective f) (P : Fin n → Fin n → Prop)
    (base : ∀ a b, G.Adj a b → P a b)
    (step : ∀ a b c, a ≠ c → f b < f a → f b < f c → P a b → P b c → P a c)
    (h : FillPath G f u v) : P u v := by
  obtain ⟨ws, hlt, hc, hd⟩ := h
  induction hlen : ws.length using Nat.strong_induction_on generalizing ws u v with
  | ind k ih =>
    by_cases he : ws = []
    · subst ws
      exact base u v hc.rel
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil ws he
    obtain ⟨w, hw, hm⟩ := ws.toFinset.exists_max_image f ⟨z, List.mem_toFinset.mpr hz⟩
    have hlow := lt_min_iff.mp (hlt w (List.mem_toFinset.mp hw))
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp hw)
    rw [List.append_assoc, List.cons_append] at hc hd
    obtain ⟨hl, hr⟩ := List.isChain_cons_split.mp hc
    have huv : u ≠ v := by
      rintro rfl
      exact hd.notMem (by simp)
    have hd' : ((u :: l) ++ w :: (r ++ [v])).Nodup := hd
    have hdl : (u :: (l ++ [w])).Nodup := by
      rw [← List.cons_append, List.nodup_append]
      refine ⟨hd'.of_append_left, by simp, ?_⟩
      intro a ha b hb
      obtain rfl := List.mem_singleton.mp hb
      exact (List.nodup_append.mp hd').2.2 a ha b (by simp)
    have hdr := hd'.of_append_right
    have hmax (x) (hx : x ∈ l ++ w :: r) (hne : x ≠ w) : f x < f w :=
      lt_of_le_of_ne (hm x (List.mem_toFinset.mpr hx)) (hf.ne hne)
    simp only [List.length_append, List.length_cons] at hlen
    apply step u w v huv hlow.1 hlow.2
    · refine ih l.length (by omega) (ws := l) (fun x hx => ?_) hl hdl rfl
      have hxw := hmax x (by simp [hx]) (fun e => by
        subst x
        exact (List.nodup_append.mp hd').2.2 w (by simp [hx]) w (by simp) rfl)
      exact lt_min (hxw.trans hlow.1) hxw
    · refine ih r.length (by omega) (ws := r) (fun x hx => ?_) hr hdr rfl
      have hxw := hmax x (by simp [hx]) (fun e => by subst x; exact hdr.notMem (by simp [hx]))
      exact lt_min hxw (hxw.trans hlow.2)

/-- Erasing cycles preserves the bound on interior ranks. -/
private theorem shorten (huv : u ≠ v) (ws : List (Fin n))
    (hlt : ∀ x ∈ ws, f x < min (f u) (f v)) (hc : (u :: (ws ++ [v])).IsChain G.Adj) :
    FillPath G f u v := by
  let good (x : Fin n) := x = v ∨ f x < min (f u) (f v)
  let rel (a b : Fin n) := G.Adj a b ∧ good b
  have hr : (u :: (ws ++ [v])).IsChain rel := by
    rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    intro a b s t he
    refine ⟨List.isChain_iff_forall_rel_of_append_cons_cons.mp hc he, ?_⟩
    have hb : b ∈ (u :: (ws ++ [v])).tail := by
      rw [he]
      cases s <;> simp
    simp only [List.tail_cons, List.mem_append, List.mem_singleton] at hb
    exact hb.elim (fun h => Or.inr (hlt b h)) Or.inl
  have hft : (u :: (ws ++ [v])).IsChainFromTo rel u v :=
    ⟨hr, by simp, rfl, by simp [List.getLast_cons]⟩
  obtain ⟨l, hl, hd⟩ := hft.exists_nodup
  cases l with
  | nil => exact (hl.ne_nil rfl).elim
  | cons a l =>
    obtain rfl : a = u := hl.head_eq
    have hn : l ≠ [] := by
      rintro rfl
      exact huv hl.getLast_eq
    have he : l.dropLast ++ [v] = l := by
      have hv : l.getLast hn = v := (List.getLast_cons hn).symm.trans hl.getLast_eq
      rw [← hv, List.dropLast_append_getLast]
    refine ⟨l.dropLast, ?_, by rw [he]; exact hl.isChain.imp fun _ _ h => h.1, by rw [he]; exact hd⟩
    intro x hx
    have hx' := List.mem_of_mem_dropLast hx
    have hgood : x = a ∨ good x := hl.isChain.induction (fun y => y = a ∨ good y) _
      (fun _ _ h _ => Or.inr h.2) (fun _ => Or.inl rfl) x (List.mem_cons_of_mem _ hx')
    have hne : x ≠ v := (List.nodup_append.mp (he.symm ▸ hd.of_cons :
      (l.dropLast ++ [v]).Nodup)).2.2 x hx v (by simp)
    exact (hgood.resolve_left (by rintro rfl; exact hd.notMem hx')).resolve_left hne

private theorem shortcut (huv : u ≠ v) (hwu : f w < f u) (hwv : f w < f v)
    (h₁ : FillPath G f u w) (h₂ : FillPath G f w v) : FillPath G f u v := by
  obtain ⟨l, hl, hc, -⟩ := h₁
  obtain ⟨r, hr, hd, -⟩ := h₂
  refine shorten huv (l ++ w :: r) ?_ ?_
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact (lt_min_iff.mp (hl x h)).2.trans (lt_min hwu hwv)
    rcases List.mem_cons.mp h with rfl | h
    · exact lt_min hwu hwv
    exact (lt_min_iff.mp (hr x h)).1.trans (lt_min hwu hwv)
  · rw [List.append_assoc, List.cons_append, List.isChain_cons_split]
    exact ⟨hc, hd⟩

end Paths

local notation "Rows" => List (ℕ × ℕ)
local notation "Cert" => (Rows × Rows)

private def covered (R : Rows) (x : ℕ) : Prop := ∃ r ∈ R, r.1 = x

private def edge (E F : Rows) (x y : ℕ) : Prop := (x, y) ∈ E ∨ (x, y) ∈ F

/-- A certificate need only overestimate the extra arcs. The checks range over listed rows,
not over all vertex numbers below `n`. -/
private def Valid (i : DirectedEliminationOrderingInstance) (F R : Rows) : Prop :=
  WellFormed i ∧ F.length ≤ i.2.2 ∧
    (∀ e ∈ i.2.1, covered R e.1 ∧ covered R e.2) ∧
    (∀ r ∈ R, r.2 < i.1 ∧ ∀ s ∈ R, r.2 = s.2 → r.1 = s.1) ∧
    ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a.1 ≠ c.1 → b.2 < a.2 → b.2 < c.2 →
      edge i.2.1 F a.1 b.1 → edge i.2.1 F b.1 c.1 → edge i.2.1 F a.1 c.1

/-- A permutation can assign a listed rank to every covered vertex. -/
private theorem extendRanks {n : ℕ} {R : Rows}
    (hr : ∀ r ∈ R, r.2 < n ∧ ∀ s ∈ R, r.2 = s.2 → r.1 = s.1) :
    ∃ f : Equiv.Perm (Fin n), ∀ x : Fin n, covered R x.val → (x.val, (f x).val) ∈ R := by
  let S := {x : Fin n // covered R x.val}
  have h : ∀ x : S, ∃ y : Fin n, (x.val.val, y.val) ∈ R := by
    intro x
    obtain ⟨r, hmem, he⟩ := x.property
    exact ⟨⟨r.2, (hr r hmem).1⟩, by rw [← he]; exact hmem⟩
  choose g hg using h
  have hi : Function.Injective g := fun x y hxy =>
    Subtype.ext (Fin.ext ((hr _ (hg x)).2 _ (hg y) (congrArg Fin.val hxy)))
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_extending_pair (fun x : S => x.val) g Subtype.val_injective hi
  exact ⟨f, fun x hx => by rw [show f x = g ⟨x, hx⟩ from hf ⟨x, hx⟩]; exact hg ⟨x, hx⟩⟩

private theorem sound {i : DirectedEliminationOrderingInstance} {F R : Rows} (h : Valid i F R) :
    WellFormed i ∧ DirectedEliminationOrderingFeasible i := by
  obtain ⟨hw, hk, hc, hr, ht⟩ := h
  obtain ⟨f, hf⟩ := extendRanks hr
  refine ⟨hw, f, f.injective, ?_⟩
  let P (u v : Fin i.1) := covered R u.val ∧ covered R v.val ∧ edge i.2.1 F u.val v.val
  have hp : ∀ u v, FillPath (Graph i) f u v → P u v := by
    intro u v
    apply propagate f.injective P
    · intro a b hab
      exact ⟨(hc _ hab).1, (hc _ hab).2, Or.inl hab⟩
    · rintro a b c hne hba hbc ⟨ha, hb, hab⟩ ⟨-, hc', hbc'⟩
      exact ⟨ha, hc', ht _ (hf a ha) _ (hf b hb) _ (hf c hc') (Fin.val_injective.ne hne)
        hba hbc hab hbc'⟩
  refine le_trans ?_ ((Set.ncard_coe_finset F.toFinset).le.trans
    (F.toFinset_card_le.trans hk))
  refine Set.ncard_le_ncard_of_injOn (Prod.map Fin.val Fin.val) ?_
    (Fin.val_injective.prodMap Fin.val_injective).injOn
  intro p hmem
  exact List.mem_toFinset.mpr ((hp _ _ hmem.2).2.2.resolve_left hmem.1)

private def Small (i : DirectedEliminationOrderingInstance) (F R : Rows) : Prop :=
  F.length ≤ (2 * i.2.1.length) ^ 2 ∧ R.length ≤ 2 * i.2.1.length ∧
    (∀ e ∈ F, e.1 < i.1 ∧ e.2 < i.1) ∧ (∀ r ∈ R, r.1 < i.1 ∧ r.2 < i.1)

/-- Every well-formed feasible instance has a small valid certificate. -/
private theorem complete {i : DirectedEliminationOrderingInstance} (hw : WellFormed i)
    (h : DirectedEliminationOrderingFeasible i) : ∃ F R, Valid i F R ∧ Small i F R := by
  classical
  obtain ⟨f, hf, hk⟩ := h
  let E := i.2.1
  let V := E.map Prod.fst ++ E.map Prod.snd
  let S := {x : Fin i.1 | x.val ∈ V}
  let T := {p : Fin i.1 × Fin i.1 | ¬ (Graph i).Adj p.1 p.2 ∧ FillPath (Graph i) f p.1 p.2}
  let F := (Set.toFinite T).toFinset.toList.map (Prod.map Fin.val Fin.val)
  let R := (Set.toFinite S).toFinset.toList.map fun x => (x.val, (f x).val)
  have hF : ∀ u v : Fin i.1, (u.val, v.val) ∈ F ↔ (u, v) ∈ T := by
    intro u v
    change Prod.map Fin.val Fin.val (u, v) ∈ F ↔ _
    unfold F
    rw [List.mem_map_of_injective (Fin.val_injective.prodMap Fin.val_injective), Finset.mem_toList,
      Set.Finite.mem_toFinset]
  have hR (r) : r ∈ R ↔ ∃ x ∈ S, (x.val, (f x).val) = r := by simp [R, S]
  have hlenF : F.length = T.ncard := by simp [F, Set.ncard_eq_toFinset_card T]
  have hlenR : R.length = S.ncard := by simp [R, Set.ncard_eq_toFinset_card S]
  have hS : S.ncard ≤ 2 * E.length := by
    have hs := Set.ncard_le_ncard_of_injOn (s := S) (t := (V.toFinset : Set ℕ)) Fin.val
      (fun _ hx => List.mem_toFinset.mpr hx) Fin.val_injective.injOn
    rw [Set.ncard_coe_finset] at hs
    simpa [V, two_mul] using hs.trans V.toFinset_card_le
  have hends (e) (he : e ∈ E) : e.1 ∈ V ∧ e.2 ∈ V :=
    ⟨List.mem_append_left _ (List.mem_map_of_mem he),
      List.mem_append_right _ (List.mem_map_of_mem he)⟩
  have hT : T ⊆ S ×ˢ S := by
    intro p hp
    exact propagate hf (fun a b => a ∈ S ∧ b ∈ S) (fun _ _ hab => hends _ hab)
      (fun _ _ _ _ _ _ hab hbc => ⟨hab.1, hbc.2⟩) hp.2
  have hadj (u v : Fin i.1) : edge E F u.val v.val ↔ FillPath (Graph i) f u v := by
    change ((Graph i).Adj u v ∨ (u.val, v.val) ∈ F) ↔ _
    rw [hF]
    constructor
    · rintro (ha | ht)
      · exact ⟨[], by simp, by simpa using ha, by
          have hne : u.val ≠ v.val := (hw.2 _ ha).2.2
          simp [show u ≠ v from fun h => hne (congrArg Fin.val h)]⟩
      · exact ht.2
    · intro hpath
      exact or_iff_not_imp_left.mpr fun hn => ⟨hn, hpath⟩
  refine ⟨F, R, ⟨hw, hlenF.le.trans hk, ?_, ?_, ?_⟩, ?_, hlenR.le.trans hS, ?_, ?_⟩
  · intro e he
    have cov (x : ℕ) (hx : x < i.1) (hmem : x ∈ V) : covered R x :=
      ⟨_, (hR _).mpr ⟨⟨x, hx⟩, hmem, rfl⟩, rfl⟩
    exact ⟨cov _ (hw.2 e he).1 (hends e he).1, cov _ (hw.2 e he).2.1 (hends e he).2⟩
  · intro r hr
    obtain ⟨x, -, rfl⟩ := (hR r).mp hr
    refine ⟨(f x).isLt, fun s hs => ?_⟩
    obtain ⟨y, -, rfl⟩ := (hR s).mp hs
    exact fun he => congrArg Fin.val (hf (Fin.ext he))
  · intro a ha b hb c hc
    obtain ⟨x, -, rfl⟩ := (hR a).mp ha
    obtain ⟨y, -, rfl⟩ := (hR b).mp hb
    obtain ⟨z, -, rfl⟩ := (hR c).mp hc
    intro hne hyx hyz hxy hyz'
    exact (hadj x z).mpr (shortcut (fun h => hne (congrArg Fin.val h)) hyx hyz
      ((hadj x y).mp hxy) ((hadj y z).mp hyz'))
  · rw [hlenF, sq]
    exact (Set.ncard_le_ncard hT).trans (Set.ncard_prod.le.trans (Nat.mul_le_mul hS hS))
  · intro e he
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
    exact ⟨p.1.isLt, p.2.isLt⟩
  · intro r hr
    obtain ⟨x, -, rfl⟩ := (hR r).mp hr
    exact ⟨x.isLt, (f x).isLt⟩

/-! ### Raw verifier

Each `allF` passes the same framed context to each iteration. In the three nested loops the
context first holds the ranks and both arc lists, then also the first row, and finally just
the first two rows and both arc lists. Comparisons use decoded numbers, not raw codes. -/

open Computability

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)

private def key : Bits → ℕ := decodeNat ∘ firstFrame
private def rank : Bits → ℕ := decodeNat ∘ afterFrame

private def hasKey (R x : Bits) := anyF (fun k r => decide (key r = decodeNat k)) x R

private def covers (R e : Bits) := hasKey R (firstFrame e) && hasKey R (afterFrame e)

private def compatible (r s : Bits) := !decide (rank r = rank s) || decide (key r = key s)

private def rankOk (ctx r : Bits) :=
  decide (rank r < key ctx) && allF compatible r (afterFrame ctx)

private def hasArc (E x y : Bits) :=
  anyF (fun k e => decide (key e = key k) && decide (rank e = rank k)) (delimit x ++ y) E

private def joined (d a b : Bits) :=
  hasArc (firstFrame d) (firstFrame a) (firstFrame b) ||
    hasArc (afterFrame d) (firstFrame a) (firstFrame b)

private def triangle (d a b c : Bits) :=
  decide (key a = key c) || (!decide (rank b < rank a) || (!decide (rank b < rank c) ||
    (!(joined d a b) || (!(joined d b c) || joined d a c))))

private def inner (ctx c : Bits) :=
  triangle (afterFrame (afterFrame ctx)) (firstFrame (afterFrame ctx)) (firstFrame ctx) c

private def middle (ctx b : Bits) :=
  allF inner (delimit b ++ (delimit (firstFrame ctx) ++ afterFrame (afterFrame ctx)))
    (firstFrame (afterFrame ctx))

private def outer (ctx a : Bits) := allF middle (delimit a ++ ctx) (firstFrame ctx)

private noncomputable def wellFormedRaw (x : Bits) :=
  let E := firstFrame (afterFrame x)
  MinimumEquivalentDigraph.exists_polyNodupPairs.choose E &&
    allF MinimumEquivalentDigraph.arcOkRaw (firstFrame x) E

private theorem wellFormedRaw_iff {x : Bits} {i : DirectedEliminationOrderingInstance}
    (hx : bitDecode x = some i) : wellFormedRaw x = true ↔ WellFormed i := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, -⟩ := decode_pair_fields hrest
  rw [wellFormedRaw, Bool.and_eq_true,
    MinimumEquivalentDigraph.exists_polyNodupPairs.choose_spec.2 _ _ he,
    allF_decode he (fun _ _ ha => MinimumEquivalentDigraph.arcOkRaw_eq _ ha), Option.some.inj hn]
  simp [WellFormed, MinimumEquivalentDigraph.arcOk, and_assoc]

private noncomputable def checkFill (x w : Bits) :=
  let E := firstFrame (afterFrame x)
  let F := firstFrame w
  let R := afterFrame w
  wellFormedRaw x &&
    (!frameLt (afterFrame (afterFrame x)) F && (allF covers R E &&
    (allF rankOk (delimit (firstFrame x) ++ R) R &&
      allF outer (delimit R ++ (delimit E ++ F)) R)))

private noncomputable def verifyFill (q : Bits × Bits) :=
  (bitDecode (α := DirectedEliminationOrderingInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && checkFill q.1 q.2

private theorem everyRow {P : Bits → Bits → Bool} {Q : ℕ × ℕ → Prop} {ctx x : Bits} {rs : Rows}
    (h : bitDecode x = some rs)
    (hp : ∀ b r, bitDecode b = some r → (P ctx b = true ↔ Q r)) :
    allF P ctx x = true ↔ ∀ r ∈ rs, Q r := by
  classical
  rw [allF_decode (Q := fun r => decide (Q r)) h (fun b r hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hp b r hb)]
  simp

private theorem fields {b : Bits} {r : ℕ × ℕ} (h : bitDecode b = some r) :
    key b = r.1 ∧ rank b = r.2 :=
  ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩

private theorem hasKey_iff {R : Bits} {rs : Rows} (h : bitDecode R = some rs) (x : Bits) :
    hasKey R x = true ↔ covered rs (decodeNat x) := by
  rw [hasKey, anyF_decode (Q := fun r => decide (r.1 = decodeNat x)) h
    (fun b r hb => by simp [(fields hb).1])]
  simp [covered]

private theorem hasArc_iff {E : Bits} {es : Rows} (h : bitDecode E = some es) (x y : Bits) :
    hasArc E x y = true ↔ (decodeNat x, decodeNat y) ∈ es := by
  rw [hasArc, anyF_decode (Q := fun e => decide (e = (decodeNat x, decodeNat y))) h
    (fun b r hb => by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
        decide_eq_true_iff, (fields hb).1, (fields hb).2]
      simp [key, rank, Prod.ext_iff])]
  simp

private theorem joined_iff {E F : Bits} {es fs : Rows} (he : bitDecode E = some es)
    (hf : bitDecode F = some fs) (a b : Bits) :
    joined (delimit E ++ F) a b = true ↔ edge es fs (key a) (key b) := by
  simp only [joined, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
    hasArc_iff he, hasArc_iff hf, edge, key, Function.comp_apply]

private theorem checkFill_iff {x w : Bits} {i : DirectedEliminationOrderingInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkFill x w = true ↔ Valid i c.1 c.2 := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hrest
  obtain ⟨hf, hr⟩ := decode_pair_fields hw
  simp only [checkFill, Bool.and_eq_true, wellFormedRaw_iff hx,
    frameLt_decode hf, Option.some.inj hk, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    Valid]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_)))
  · apply everyRow he
    intro b e hb
    rw [covers, Bool.and_eq_true, hasKey_iff hr, hasKey_iff hr,
      Option.some.inj (decode_pair_fields hb).1, Option.some.inj (decode_pair_fields hb).2]
  · apply everyRow hr
    intro b r hb
    simp only [rankOk, key, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      (fields hb).2, Option.some.inj hn, Bool.and_eq_true, decide_eq_true_eq]
    refine and_congr Iff.rfl (everyRow hr ?_)
    intro d s hd
    simp [compatible, (fields hb).1, (fields hb).2, (fields hd).1, (fields hd).2, imp_iff_not_or]
  · apply everyRow hr
    intro a u ha
    rw [outer, firstFrame_delimit]
    apply everyRow hr
    intro b v hb
    simp only [middle, firstFrame_delimit, afterFrame_delimit]
    apply everyRow hr
    intro d z hd
    simp only [inner, firstFrame_delimit, afterFrame_delimit, triangle, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq, joined_iff he hf,
      (fields ha).1, (fields ha).2, (fields hb).2, (fields hd).1, (fields hd).2]
    simp only [imp_iff_not_or, ne_eq, not_not, decide_eq_true_eq, joined_iff he hf,
      (fields ha).1, (fields hb).1, (fields hd).1]

/-! ### Polynomial running time and certificate length -/

private theorem polyJoined {D A B : Bits → Bits} (hd : IsPolyTime D) (ha : IsPolyTime A)
    (hb : IsPolyTime B) : IsPolyTime fun s => joined (D s) (A s) (B s) := by
  have l := polyFirstFrame
  have r := polyAfterFrame
  have matchPair : IsPolyTime fun s =>
      decide (key (afterFrame s) = key (firstFrame s)) &&
      decide (rank (afterFrame s) = rank (firstFrame s)) :=
    combine Bool.and (polyNatEq (r.comp l) (l.comp l)) (polyNatEq (r.comp r) (l.comp r))
  have h := polyPack (ha.comp l) (hb.comp l)
  exact combine Bool.or (polyAnyF matchPair h (hd.comp l)) (polyAnyF matchPair h (hd.comp r))

private theorem polyInner : IsPolyTime fun s => inner (firstFrame s) (afterFrame s) := by
  have l := polyFirstFrame
  have r := polyAfterFrame
  have a := (l.comp r).comp l
  have b := l.comp l
  have c := r
  have d := (l.comp r).comp r
  exact combine Bool.or (polyNatEq (a.comp l) (c.comp l))
    (combine Bool.or (polyNotB (polyNatLt (b.comp r) (a.comp r)))
      (combine Bool.or (polyNotB (polyNatLt (b.comp r) (c.comp r)))
        (combine Bool.or (polyNotB (polyJoined d a b))
          (combine Bool.or (polyNotB (polyJoined d b c)) (polyJoined d a c)))))

private theorem polyCheckFill {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkFill (X s) (W s) := by
  have l := polyFirstFrame
  have r := polyAfterFrame
  have hkey : IsPolyTime fun s => decide (key (afterFrame s) = decodeNat (firstFrame s)) :=
    polyNatEq (r.comp l) l
  have hc : IsPolyTime fun s => covers (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF hkey (r.comp l) l) (polyAnyF hkey (r.comp r) l)
  have hcomp : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (l.comp r) (r.comp r))) (polyNatEq (l.comp l) (r.comp l))
  have hr : IsPolyTime fun s => rankOk (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (r.comp r) (l.comp l)) (polyAllF hcomp r (l.comp r))
  have hm : IsPolyTime fun s => middle (firstFrame s) (afterFrame s) :=
    polyAllF polyInner (polyPack r (polyPack (l.comp l) ((l.comp r).comp r))) ((l.comp r).comp l)
  have ho : IsPolyTime fun s => outer (firstFrame s) (afterFrame s) :=
    polyAllF hm (polyPack r l) (l.comp l)
  have hE := (hx.comp r).comp l
  have hF := hw.comp l
  have hR := hw.comp r
  have hValid : IsPolyTime fun s => wellFormedRaw (X s) :=
    combine Bool.and (hE.comp MinimumEquivalentDigraph.exists_polyNodupPairs.choose_spec.1)
      (polyAllF MinimumEquivalentDigraph.polyArcOkRaw (hx.comp l) hE)
  exact combine Bool.and hValid
    (combine Bool.and (polyNotB (polyFrameLt ((hx.comp r).comp r) hF))
      (combine Bool.and (polyAllF hc hR hE)
        (combine Bool.and (polyAllF hr (polyPack (hx.comp l) hR) hR)
          (polyAllF ho (polyPack hR (polyPack hE hF)) hR))))

open Cslib.Complexity.PolynomialEncoding

private theorem polyVerifyFill : IsPolyTime verifyFill := by
  have hrows : PolyDecodable Rows :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable DirectedEliminationOrderingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hrows polyDecodable_nat)
  have hc : PolyDecodable Cert := polyDecodable_prod hrows hrows
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyCheckFill hx hw)) ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verifyFill]

private theorem shortCert {x : Bits} {i : DirectedEliminationOrderingInstance} {F R : Rows}
    (hx : bitDecode x = some i) (hs : Small i F R) :
    (bitEncode (F, R)).length ≤ 64 * (x.length + 1) ^ 3 := by
  obtain ⟨hF, hR, hf, hr⟩ := hs
  have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : i.1.size ≤ x.length := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    have h := MinimumEquivalentDigraph.size_decodeNat_le p
    rw [Option.some.inj hp] at h
    rw [List.length_append, length_delimit]
    omega
  have bound (L : Rows) (h : ∀ e ∈ L, e.1 < i.1 ∧ e.2 < i.1) :
      (bitEncode L).length ≤ L.length * (2 * (3 * x.length + 1) + 1) := by
    apply MinimumEquivalentDigraph.length_encode_list_le
    intro e hmem
    have h₁ := (Nat.size_le_size (h e hmem).1.le).trans hn
    have h₂ := (Nat.size_le_size (h e hmem).2.le).trans hn
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have h₁ := (bound F hf).trans (Nat.mul_le_mul_right _
    (hF.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 he) 2)))
  have h₂ := (bound R hr).trans (Nat.mul_le_mul_right _ (hR.trans (Nat.mul_le_mul_left 2 he)))
  change (delimit (bitEncode F) ++ bitEncode R).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-- **DIRECTED ELIMINATION ORDERING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem directedEliminationOrdering_mem_NP :
    directedEliminationOrderingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verifyFill, polyVerifyFill, fun x => ?_⟩
  cases hx : bitDecode (α := DirectedEliminationOrderingInstance) x with
  | none => simp [directedEliminationOrderingDec, verifyFill, hx]
  | some i =>
    simp only [directedEliminationOrderingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, h⟩
      obtain ⟨F, R, hv, hs⟩ := complete hw h
      have hc : bitDecode (α := Cert) (bitEncode (F, R)) = some (F, R) := bitDecode_bitEncode _
      exact ⟨bitEncode (F, R), by simpa using shortCert hx hs,
        by simp [verifyFill, hx, hc, (checkFill_iff hx hc).mpr hv]⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verifyFill, hw] at hv
      | some c =>
        apply sound (F := c.1) (R := c.2)
        exact (checkFill_iff hx hw).mp (by simpa [verifyFill, hx, hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.DirectedEliminationOrdering
