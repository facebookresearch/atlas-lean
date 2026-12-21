/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegistersDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.CodeGenerationWithUnlimitedRegistersMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Commutative code generation with unlimited registers belongs to NP

The certificate consists of an instance whose arc labels specify the operand order at each
vertex, followed by a certificate for the ordered machine. For input length `n` and ordered
certificate bound `p`, the combined certificate bound is `2 * n + 1 + p.eval n` bits.

The verifier checks that the input decodes and that, at each vertex, arcs to distinct children
have distinct labels. It compares the vertex counts, instruction bounds and lists of arc
endpoints of the two instances. It checks the ordered certificate's length against the bound
for the relabelled instance and runs the ordered machine's verifier.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegisters

open CodeGenerationWithUnlimitedRegisters (Graph IsLeaf Registers Instruction Step
  CodeGenerationWithUnlimitedRegistersFeasible codeGenerationWithUnlimitedRegistersDec
  codeGenerationWithUnlimitedRegisters_mem_NP)
open Function (update Injective)

local notation "InstanceC" => CommutativeCodeGenerationUnlimitedRegistersInstance
local notation "EdgeC" => ℕ × ℕ × Bool

private def wireEnds (e : EdgeC) := (e.1, e.2.1)

private def validSides (E : List EdgeC) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, a.1 = b.1 → a.2.1 ≠ b.2.1 → a.2.2 ≠ b.2.2

private def swapOperand (d : ℕ → Bool) (e : EdgeC) : EdgeC :=
  (e.1, e.2.1, if d e.1 then !e.2.2 else e.2.2)

private def orientGraph (i : InstanceC) (d : ℕ → Bool) : InstanceC :=
  (i.1, i.2.1.map (swapOperand d), i.2.2)

variable {n k : ℕ} {E F : List EdgeC} {i : InstanceC}

private theorem sameSkeleton (h : E.map wireEnds = F.map wireEnds) (v w : ℕ) :
    (∃ b, (v, w, b) ∈ E) ↔ ∃ b, (v, w, b) ∈ F := by
  have eq (L : List EdgeC) : (∃ b, (v, w, b) ∈ L) ↔ (v, w) ∈ L.map wireEnds := by
    constructor
    · rintro ⟨b, hb⟩
      exact List.mem_map.mpr ⟨_, hb, rfl⟩
    · rintro hm
      obtain ⟨⟨x, y, b⟩, hb, he⟩ := List.mem_map.mp hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (x, y) = (v, w) from he)
      exact ⟨b, hb⟩
  rw [eq E, eq F, h]

private theorem transferWF (h : E.map wireEnds = F.map wireEnds) (hs : validSides F)
    (hw : WellFormed (n, E, k)) : WellFormed (n, F, k) := by
  obtain ⟨hd, hb, hc, ho, _, hp⟩ := hw
  have he : (Graph (n, E, k)).Adj = (Graph (n, F, k)).Adj :=
    funext fun v => funext fun w => propext (sameSkeleton h v w)
  refine ⟨h ▸ (show (E.map wireEnds).Nodup from hd), ?_, ?_, ?_, hs, hp⟩
  · rintro ⟨v, w, b⟩ hm
    obtain ⟨c, hm'⟩ := (sameSkeleton h v w).mpr ⟨b, hm⟩
    exact hb (v, w, c) hm'
  · rw [← he]; exact hc
  · rw [← he]; exact ho

private theorem orientEdges (i : InstanceC) (d : ℕ → Bool) :
    i.2.1.map wireEnds = (orientGraph i d).2.1.map wireEnds := by
  rw [orientGraph, List.map_map]
  rfl

private theorem orientWF (hw : WellFormed i) (d : ℕ → Bool) : WellFormed (orientGraph i d) := by
  apply transferWF (orientEdges i d) _ hw
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  intro he hn
  have hxy := hw.2.2.2.2.1 x hx y hy he hn
  change x.1 = y.1 at he
  simp only [swapOperand, he]
  split <;> simp [hxy]

private theorem chooseProgram {α : Type} (P : Fin k → α → Prop) (h : ∀ j, ∃ ins, P j ins) :
    ∃ p : List α, ∃ e : p.length = k, ∀ j : Fin p.length, P (j.cast e) p[j] := by
  choose f hf using h
  refine ⟨List.ofFn f, List.length_ofFn, fun j => ?_⟩
  change P _ (List.ofFn f)[j.val]
  rw [List.getElem_ofFn]
  exact hf _

-- A step on a valid relabelling can overwrite the same register on the original machine.
private theorem stepOnSkeleton (h : E.map wireEnds = F.map wireEnds) (hs : validSides E)
    (hd : (F.map wireEnds).Nodup) {s t : Registers n} {ins : Instruction}
    (hst : Step (n, F, k) s ins t) : ∃ c, CommStep (n, E, k) s c t := by
  cases ins with
  | copy a b => exact ⟨.base (.copy a b), hst⟩
  | op a b =>
    obtain ⟨v, u, w, ha, hb, hu, hw, ht⟩ := hst
    have ne : u.val ≠ w.val := by
      intro he
      have eq := List.inj_on_of_nodup_map hd hu hw (congrArg (v.val, ·) he)
      exact (by decide : true ≠ false) (congrArg (fun e : EdgeC => e.2.2) eq)
    obtain ⟨l, hl⟩ := (sameSkeleton h v u).mpr ⟨true, hu⟩
    obtain ⟨r, hr⟩ := (sameSkeleton h v w).mpr ⟨false, hw⟩
    have diff : l ≠ r := hs _ hl _ hr rfl ne
    cases l <;> cases r
    · exact (diff rfl).elim
    · exact ⟨.opRev a b, v, w, u, hb, ha, hr, hl, ht⟩
    · exact ⟨.base (.op a b), v, u, w, ha, hb, hl, hr, ht⟩
    · exact (diff rfl).elim

private theorem parentToComm (h : E.map wireEnds = F.map wireEnds) (hs : validSides E)
    (hw : WellFormed (n, F, k)) (hf : CodeGenerationWithUnlimitedRegistersFeasible (n, F, k)) :
    WellFormed (n, E, k) ∧ CommutativeCodeGenerationUnlimitedRegistersFeasible (n, E, k) := by
  refine ⟨transferWF h.symm hs hw, ?_⟩
  obtain ⟨p, hp, s, hi, hu, ht, hr⟩ := hf
  have step (j : Fin p.length) : ∃ c, CommStep (n, E, k) (s j.castSucc) c (s j.succ) :=
    stepOnSkeleton h hs hw.1 (ht j)
  obtain ⟨q, he, hq⟩ := chooseProgram (k := p.length) (fun j c =>
    CommStep (n, E, k) (s j.castSucc) c (s j.succ)) step
  have leaf (v : Fin n) : IsLeaf (n, E, k) v ↔ IsLeaf (n, F, k) v :=
    forall_congr' fun w => not_congr (sameSkeleton h v w)
  have hlen := congrArg Nat.succ he
  refine ⟨q, he.trans_le hp, fun j => s (j.cast hlen),
    fun r v hv => (leaf v).mpr (hi r v hv), fun v hv => hu v ((leaf v).mp hv), hq, ?_⟩
  intro v hv
  obtain ⟨j, r, hj⟩ := hr v (fun w hw => hv w ((sameSkeleton h w v).mpr hw))
  exact ⟨j.cast hlen.symm, r, hj⟩

/-! ### Replaying a prefix with requests for saved results -/

private def parentVisit (i : InstanceC) (S : Set (Fin i.1)) (k : ℕ) (t : Registers i.1) : Prop :=
  ∃ s : Fin (k + 1) → Registers i.1, s (Fin.last k) = t ∧
    (∀ r v, s 0 r = some v → IsLeaf i v) ∧ (∀ v, IsLeaf i v → ∃! r, s 0 r = some v) ∧
    (∀ j : Fin k, ∃ ins, Step i (s j.castSucc) ins (s j.succ)) ∧
    ∀ v ∈ S, ∃ j r, s j r = some v

variable {S T : Set (Fin i.1)} {s t : Registers i.1}

private theorem parentVisit.append (h : parentVisit i S k s) {ins} (hs : Step i s ins t) :
    parentVisit i S (k + 1) t := by
  obtain ⟨f, rfl, hi, hu, ht, hv⟩ := h
  let g : Fin (k + 1 + 1) → Registers i.1 := Fin.snoc f t
  have eq (j : Fin (k + 1)) : g j.castSucc = f j := Fin.snoc_castSucc ..
  refine ⟨g, Fin.snoc_last .., ?_, ?_, ?_, ?_⟩
  · rw [show g 0 = f 0 from eq 0]; exact hi
  · rw [show g 0 = f 0 from eq 0]; exact hu
  · intro j
    rw [eq]
    cases j using Fin.lastCases with
    | last => rw [Fin.succ_last, show g (Fin.last (k + 1)) = t from Fin.snoc_last ..]; exact ⟨_, hs⟩
    | cast j => rw [Fin.succ_castSucc, eq]; exact ht j
  · intro v hm
    obtain ⟨j, r, hj⟩ := hv v hm
    exact ⟨j.castSucc, r, by rw [eq, hj]⟩

-- A repeated computation may overwrite a different operand from the first. Fix the order
-- at the first computation and replace each later computation by a copy saved at that time.
-- ReplayPrefix allows any number of such requests, charging one instruction per copy.
-- The layout ρ reserves infinitely many addresses for future requests. R names the slots
-- in which copies are requested; z specifies their contents.
private def ReplayPrefix (i : InstanceC) (S : Set (Fin i.1)) (k : ℕ) (s : Registers i.1) : Prop :=
  ∀ ρ : ℕ → ℕ, Injective ρ → (Set.range ρ)ᶜ.Infinite →
    ∀ (R : Finset ℕ) (z : Registers i.1), (∀ a, ρ a ∉ R) →
      (∀ r ∈ R, ∃ v ∈ S, z r = some v) →
      ∃ t, parentVisit i S (k + R.card) t ∧ (∀ a, t (ρ a) = s a) ∧ ∀ r ∈ R, t r = z r

-- Add the currently held values to the set of past values. If a request is new, handle
-- the other requests first, then copy from the current register into the requested slot.
private theorem ReplayPrefix.promote (h : ReplayPrefix i S k s)
    (hT : ∀ v ∈ T, v ∈ S ∨ ∃ a, s a = some v) : ReplayPrefix i T k s := by
  intro ρ hρ hf R z hd hz
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases old : ∀ r ∈ R, ∃ v ∈ S, z r = some v
    · obtain ⟨t, ⟨f, he, hi, hu, ht, hv⟩, hm, hr⟩ := h ρ hρ hf R z hd old
      refine ⟨t, ⟨f, he, hi, hu, ht, ?_⟩, hm, hr⟩
      intro v hmem
      rcases hT v hmem with h' | ⟨a, ha⟩
      · exact hv v h'
      · exact ⟨Fin.last _, ρ a, by rw [he, hm, ha]⟩
    push Not at old
    obtain ⟨r, hr, hn⟩ := old
    obtain ⟨v, hv, he⟩ := hz r hr
    obtain ⟨a, ha⟩ := (hT _ hv).resolve_left (fun hh => hn v hh he)
    obtain ⟨t, ht, hm, hc⟩ := ih (R.erase r) (Finset.erase_ssubset hr)
      (fun a hu => hd a (Finset.mem_of_mem_erase hu))
      (fun b hb => hz b (Finset.mem_of_mem_erase hb))
    have cp : Step i t (.copy r (ρ a)) (update t r (t (ρ a))) := rfl
    refine ⟨update t r (t (ρ a)), ?_, ?_, ?_⟩
    · have eq := Finset.card_erase_add_one hr
      convert ht.append cp using 1
      omega
    · intro b
      rw [Function.update_of_ne (show ρ b ≠ r from fun e => hd b (e.symm ▸ hr)), hm]
    · intro b hb
      by_cases e : b = r
      · rw [e, Function.update_self, hm, ha, he]
      · rw [Function.update_of_ne e, hc b (Finset.mem_erase.mpr ⟨e, hb⟩)]

private theorem ReplayPrefix.writeLayout (h : ReplayPrefix i S k s) (a : ℕ) (v : Option (Fin i.1))
    (step : ∀ (ρ : ℕ → ℕ) (t : Registers i.1), (∀ b, t (ρ b) = s b) →
      ∃ ins, Step i t ins (update t (ρ a) v)) :
    ReplayPrefix i S (k + 1) (update s a v) := by
  intro ρ hρ hf R z hd hz
  obtain ⟨t, ht, hm, hr⟩ := h ρ hρ hf R z hd hz
  obtain ⟨ins, hs⟩ := step ρ t hm
  refine ⟨_, by rw [Nat.add_right_comm]; exact ht.append hs, ?_, ?_⟩
  · intro b
    by_cases he : b = a
    · simp [he]
    · rw [Function.update_of_ne (hρ.ne he), hm, Function.update_of_ne he]
  · intro r hu
    rw [Function.update_of_ne (show r ≠ ρ a from fun e => hd a (e ▸ hu)), hr r hu]

-- Move the old destination out of the way and request a copy at its address instead.
private theorem ReplayPrefix.copyRequest (h : ReplayPrefix i S k s) {v : Fin i.1} (hv : v ∈ S)
    (a : ℕ) : ReplayPrefix i S (k + 1) (update s a (some v)) := by
  intro ρ hρ hf R z hd hz
  obtain ⟨b, hb, hb'⟩ := (hf.sdiff R.finite_toSet).nonempty
  let σ := update ρ a b
  have ne (c : ℕ) : ρ c ≠ b := fun he => hb ⟨c, he⟩
  have hσ : Injective σ := by
    intro x y he
    by_cases hx : x = a <;> by_cases hy : y = a <;>
      simp_all only [σ, Function.update_apply, ↓reduceIte, Ne.symm (ne _), hρ.eq_iff]
  have fs : (Set.range σ)ᶜ.Infinite := by
    refine (hf.sdiff (Set.finite_singleton b)).mono ?_
    rintro x ⟨hx, hx'⟩ ⟨y, rfl⟩
    by_cases hy : y = a
    · exact hx' (by simp [σ, hy])
    · exact hx ⟨y, (Function.update_of_ne hy _ _).symm⟩
  have disj (c : ℕ) : σ c ∉ insert (ρ a) R := by
    by_cases hc : c = a
    · simp [σ, hc, (ne a).symm, show b ∉ R from hb']
    · simp [σ, hc, hρ.eq_iff, hd c]
  have req (r : ℕ) (hr : r ∈ insert (ρ a) R) :
      ∃ w ∈ S, update z (ρ a) (some v) r = some w := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨v, hv, Function.update_self ..⟩
    · rw [Function.update_of_ne (show r ≠ ρ a from fun e => hd a (e ▸ hr))]
      exact hz r hr
  obtain ⟨t, ht, hm, hr⟩ := h σ hσ fs _ _ disj req
  rw [Finset.card_insert_of_notMem (hd a), ← Nat.add_assoc] at ht
  refine ⟨t, by rw [Nat.add_right_comm]; exact ht, ?_, ?_⟩
  · intro c
    by_cases hc : c = a
    · rw [hc, hr _ (Finset.mem_insert_self ..), Function.update_self, Function.update_self]
    · simpa [σ, hc] using hm c
  · intro r hu
    rw [hr r (Finset.mem_insert_of_mem hu),
      Function.update_of_ne (show r ≠ ρ a from fun e => hd a (e ▸ hu))]

-- Only the choices at already visited vertices matter to the replay.
private def prefixPlan (i : InstanceC) (S : Set (Fin i.1)) (k : ℕ) (s : Registers i.1) : Prop :=
  ∃ d : ℕ → Bool, ∀ g : ℕ → Bool, (∀ v ∈ S, g v.val = d v.val) →
    ReplayPrefix (orientGraph i g) S k s

private theorem replayStart (hi : ∀ r v, s r = some v → IsLeaf i v)
    (hu : ∀ v, IsLeaf i v → ∃! r, s r = some v) :
    prefixPlan i {v | ∃ r, s r = some v} 0 s := by
  classical
  refine ⟨fun _ => false, fun g _ => ?_⟩
  apply ReplayPrefix.promote (S := ∅) _ (fun _ hv => Or.inr hv)
  intro ρ hρ _ R z _ hz
  have empty : R = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => by
    obtain ⟨v, hv, _⟩ := hz r hr
    exact hv
  subst R
  let t : Registers i.1 := fun r => if h : ∃ a, ρ a = r then s h.choose else none
  have atSlot (a : ℕ) : t (ρ a) = s a := by
    have he : ∃ b, ρ b = ρ a := ⟨a, rfl⟩
    rw [show t (ρ a) = _ from dite_eq_left he, hρ he.choose_spec]
  have slot {r : ℕ} {v : Fin i.1} (hr : t r = some v) : ∃ a, ρ a = r ∧ s a = some v := by
    unfold t at hr
    split at hr
    · rename_i h
      exact ⟨_, h.choose_spec, hr⟩
    · contradiction
  have leaf (v : Fin i.1) : IsLeaf i v ↔ IsLeaf (orientGraph i g) v :=
    forall_congr' fun w => not_congr (sameSkeleton (orientEdges i g) v w)
  refine ⟨t, ⟨fun _ => t, rfl, ?_, ?_, fun j => Fin.elim0 j, by simp⟩, atSlot, by simp⟩
  · intro r v hr
    obtain ⟨a, _, ha⟩ := slot hr
    exact (leaf v).mp (hi a v ha)
  · intro v hv
    obtain ⟨a, ha, hun⟩ := hu v ((leaf v).mpr hv)
    refine ⟨ρ a, (atSlot a).trans ha, ?_⟩
    intro r hr
    obtain ⟨b, rfl, hb⟩ := slot hr
    exact congrArg ρ (hun b hb)

-- `side` is the label on the operand being overwritten. On a first visit we can still
-- flip the labels at v; on a repeat visit we pay for a saved copy instead.
private theorem replayOperation (h : prefixPlan i S k s) {a b : ℕ} {v u w : Fin i.1}
    (ha : s a = some u) (hb : s b = some w) (side : Bool)
    (hu : (v.val, u.val, side) ∈ i.2.1) (hw : (v.val, w.val, !side) ∈ i.2.1) :
    prefixPlan i (S ∪ {x | ∃ r, update s a (some v) r = some x}) (k + 1) (update s a (some v)) := by
  obtain ⟨d, hd⟩ := h
  by_cases hv : v ∈ S
  · refine ⟨d, fun g hg => ?_⟩
    exact ((hd g (fun x hx => hg x (Or.inl hx))).copyRequest hv a).promote (fun _ hx => hx)
  refine ⟨update d v.val (!side), fun g hg => ?_⟩
  have agree (x : Fin i.1) (hx : x ∈ S) : g x.val = d x.val := by
    have hne : x.val ≠ v.val := fun e => hv ((Fin.ext e : x = v) ▸ hx)
    rw [hg x (Or.inl hx), Function.update_of_ne hne]
  have pick : g v.val = !side := by
    rw [hg v (Or.inr ⟨a, Function.update_self ..⟩), Function.update_self]
  refine ReplayPrefix.promote (i := orientGraph i g) (S := S) ?_ (fun _ hx => hx)
  apply (hd g agree).writeLayout
  intro ρ t ht
  refine ⟨.op (ρ a) (ρ b), v, u, w, (ht a).trans ha, (ht b).trans hb, ?_, ?_, rfl⟩
  · exact List.mem_map.mpr ⟨_, hu, by cases side <;> simp [swapOperand, pick]⟩
  · exact List.mem_map.mpr ⟨_, hw, by cases side <;> simp [swapOperand, pick]⟩

private theorem replayStep (h : prefixPlan i S k s) {ins : CommInstruction}
    (hs : CommStep i s ins t) :
    prefixPlan i (S ∪ {v | ∃ r, t r = some v}) (k + 1) t := by
  cases ins with
  | base ins =>
    cases ins with
    | copy a b =>
      change t = update s a (s b) at hs
      subst t
      obtain ⟨d, hd⟩ := h
      refine ⟨d, fun g hg => ?_⟩
      refine ReplayPrefix.promote (i := orientGraph i g) (S := S) ?_ (fun _ hx => hx)
      apply (hd g (fun v hv => hg v (Or.inl hv))).writeLayout
      intro ρ t ht
      exact ⟨.copy (ρ a) (ρ b), by simp [Step, ht]⟩
    | op a b =>
      obtain ⟨v, u, w, ha, hb, hu, hw, rfl⟩ := hs
      exact replayOperation h ha hb true hu hw
  | opRev a b =>
    obtain ⟨v, u, w, hb, ha, hu, hw, rfl⟩ := hs
    exact replayOperation h ha hb false hw hu

private theorem visitToProgram (h : parentVisit i S k t) (hk : k ≤ i.2.2)
    (hS : ∀ v, (∀ w, ¬ (Graph i).Adj w v) → v ∈ S) :
    CodeGenerationWithUnlimitedRegistersFeasible i := by
  obtain ⟨f, _, hi, hu, ht, hv⟩ := h
  obtain ⟨p, rfl, hp⟩ := chooseProgram (k := k) (fun j c => Step i (f j.castSucc) c
    (f j.succ)) ht
  exact ⟨p, hk, f, hi, hu, hp, fun v hr => hv v (hS v hr)⟩

private theorem commToParent (h : CommutativeCodeGenerationUnlimitedRegistersFeasible i) :
    ∃ d, CodeGenerationWithUnlimitedRegistersFeasible (orientGraph i d) := by
  obtain ⟨p, hp, f, hi, hu, ht, hr⟩ := h
  let seen (j : Fin (p.length + 1)) := {v | ∃ l ≤ j, ∃ r, f l r = some v}
  have plan (j : Fin (p.length + 1)) : prefixPlan i (seen j) j.val (f j) := by
    induction j using Fin.induction with
    | zero =>
      have eq : seen 0 = {v | ∃ r, f 0 r = some v} := by ext; simp [seen]
      rw [eq]
      exact replayStart hi hu
    | succ j ih =>
      have eq : seen j.succ = seen j.castSucc ∪ {v | ∃ r, f j.succ r = some v} := by
        ext v
        constructor
        · rintro ⟨l, hl, hm⟩
          rcases hl.eq_or_lt with rfl | hlt
          · exact Or.inr hm
          · exact Or.inl ⟨l, Nat.le_of_lt_succ hlt, hm⟩
        · rintro (⟨l, hl, hm⟩ | hm)
          · exact ⟨l, hl.trans Fin.castSucc_lt_succ.le, hm⟩
          · exact ⟨_, le_rfl, hm⟩
      rw [eq]
      exact replayStep ih (ht j)
  obtain ⟨d, hd⟩ := plan (Fin.last p.length)
  have free : (Set.range (fun r : ℕ => 2 * r))ᶜ.Infinite := by
    have inj : Injective (fun r : ℕ => 2 * r + 1) := by intro a b he; dsimp at he; omega
    refine (Set.infinite_range_of_injective inj).mono ?_
    rintro _ ⟨r, rfl⟩ ⟨a, he⟩
    dsimp at he
    omega
  obtain ⟨t, hv, _⟩ := hd d (fun _ _ => rfl) _ (by intro a b he; dsimp at he; omega)
    free ∅ (fun _ => none) (by simp) (by simp)
  refine ⟨d, visitToProgram hv hp ?_⟩
  intro v hroot
  obtain ⟨l, r, hl⟩ := hr v (fun w hw => hroot w ((sameSkeleton (orientEdges i d) w v).mp hw))
  exact ⟨l, Fin.le_last _, r, hl⟩

/-! ### Checking the guessed operand order on the bit strings -/

open BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyFromRaw polySize polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

-- Reuse the two raw numeral fields, even if they are not canonical encodings.
private theorem flipPayload {x : Bits} {e : EdgeC} (h : bitDecode x = some e) (d : ℕ → Bool) :
    ∃ y : Bits, y.length = x.length ∧ bitDecode y = some (swapOperand d e) := by
  obtain ⟨u, t, rfl, hu, ht⟩ := decoded_pair_parts h
  obtain ⟨v, b, rfl, hv, hb⟩ := decoded_pair_parts ht
  obtain rfl := bool_eq_of_decode hb
  refine ⟨delimit u ++ (delimit v ++ [(swapOperand d e).2.2]), by simp, ?_⟩
  have bit (c : Bool) : bitDecode [c] = some c := rfl
  simp only [bitDecode_prod_eq, undelimit_delimit, Option.bind_some, hu, hv, bit, Option.map_some]
  rfl

private theorem orientPayload {x : Bits} (h : bitDecode x = some E) (d : ℕ → Bool) :
    ∃ y : Bits, y.length = x.length ∧ bitDecode y = some (E.map (swapOperand d)) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some E at h
  obtain ⟨blocks, he, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound he]
  have rel := List.mapM_eq_some_iff_forall₂.mp hm
  clear h he hm
  induction rel with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons h _ ih =>
    obtain ⟨y, hy, hd⟩ := ih
    obtain ⟨p, hp, he⟩ := flipPayload h d
    refine ⟨delimit p ++ y, by simp [hy, hp], ?_⟩
    rw [decode_list_delimit, he, hd]
    rfl

private theorem orientLength {x : Bits} (h : bitDecode x = some i) (d : ℕ → Bool) :
    ∃ y : Bits, y.length = x.length ∧ bitDecode y = some (orientGraph i d) := by
  obtain ⟨v, t, rfl, hv, ht⟩ := decoded_pair_parts h
  obtain ⟨e, b, rfl, he, hb⟩ := decoded_pair_parts ht
  obtain ⟨p, hp, hd⟩ := orientPayload he d
  refine ⟨delimit v ++ (delimit p ++ b), by simp [hp], ?_⟩
  simp only [bitDecode_prod_eq, undelimit_delimit, Option.bind_some, hv, hd, hb, Option.map_some]
  rfl

private def rawArcMatch (_ a b : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (firstFrame (afterFrame a)) = decodeNat (firstFrame (afterFrame b)))

private def rawSides (a b : Bits) : Bool :=
  !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
    decide (decodeNat (firstFrame (afterFrame a)) = decodeNat (firstFrame (afterFrame b))) ||
    ((afterFrame (afterFrame a)).headD false != (afterFrame (afterFrame b)).headD false)

private def sidesCheck (x y : Bits) : Bool :=
  let e := firstFrame (afterFrame x)
  let f := firstFrame (afterFrame y)
  decide (decodeNat (firstFrame x) = decodeNat (firstFrame y)) &&
    (decide (decodeNat (afterFrame (afterFrame x)) = decodeNat (afterFrame (afterFrame y))) &&
    (all2 rawArcMatch e e f && allF (fun es a => allF rawSides a es) e e))

private theorem arcPayload {x : Bits} {e : EdgeC} (h : bitDecode x = some e) :
    decodeNat (firstFrame x) = e.1 ∧ decodeNat (firstFrame (afterFrame x)) = e.2.1 ∧
      (afterFrame (afterFrame x)).headD false = e.2.2 := by
  obtain ⟨hv, ht⟩ := decode_pair_fields h
  obtain ⟨hu, hb⟩ := decode_pair_fields ht
  exact ⟨Option.some.inj hv, Option.some.inj hu, by rw [bool_eq_of_decode hb]; rfl⟩

private theorem matchEnds_iff (E F : List EdgeC) :
    (E.length = F.length ∧ ∀ p ∈ E.zip F, wireEnds p.1 = wireEnds p.2) ↔
      E.map wireEnds = F.map wireEnds := by
  induction E generalizing F with
  | nil => cases F <;> simp
  | cons a E ih =>
    cases F with
    | nil => simp
    | cons b F =>
      simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.forall_mem_cons,
        List.map_cons, List.cons.injEq, ← ih F]
      exact and_left_comm

private theorem sidesCheck_iff {x y : Bits} {j : InstanceC} (hx : bitDecode x = some i)
    (hy : bitDecode y = some j) : sidesCheck x y = true ↔ i.1 = j.1 ∧ i.2.2 = j.2.2 ∧
      i.2.1.map wireEnds = j.2.1.map wireEnds ∧ validSides i.2.1 := by
  classical
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  obtain ⟨hn', ht'⟩ := decode_pair_fields hy
  obtain ⟨hf, hk'⟩ := decode_pair_fields ht'
  let ok (a b : EdgeC) := a.1 = b.1 → a.2.1 ≠ b.2.1 → a.2.2 ≠ b.2.2
  have labels := allF_decode (P := fun es a => allF rawSides a es)
    (c := firstFrame (afterFrame x)) (Q := fun a => decide (∀ b ∈ i.2.1, ok a b)) he (by
      intro a u h
      obtain ⟨h₁, h₂, h₃⟩ := arcPayload h
      rw [allF_decode (Q := fun b => decide (ok u b)) he ?_]
      · rw [Bool.eq_iff_iff]; simp
      · intro b v hv
        obtain ⟨k₁, k₂, k₃⟩ := arcPayload hv
        rw [Bool.eq_iff_iff, rawSides, h₁, h₂, h₃, k₁, k₂, k₃]
        simp [ok, imp_iff_not_or, or_assoc])
  have pairs := all2_decode (P := rawArcMatch) (c := firstFrame (afterFrame x))
    (Q := fun a b => decide (wireEnds a = wireEnds b)) he hf (by
      intro a b u v ha hb
      obtain ⟨h₁, h₂, _⟩ := arcPayload ha
      obtain ⟨k₁, k₂, _⟩ := arcPayload hb
      simp [rawArcMatch, wireEnds, h₁, h₂, k₁, k₂])
  simp only [sidesCheck, labels, pairs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    show decodeNat (firstFrame x) = i.1 from Option.some.inj hn,
    show decodeNat (firstFrame y) = j.1 from Option.some.inj hn',
    show decodeNat (afterFrame (afterFrame x)) = i.2.2 from Option.some.inj hk,
    show decodeNat (afterFrame (afterFrame y)) = j.2.2 from Option.some.inj hk',
    matchEnds_iff, validSides, ok]

private theorem polySidesCheck {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => sidesCheck (x s) (y s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have e := (hx.comp r).comp f
  have b := r.comp f
  have c := r.comp r
  have pair : IsPolyTime fun s => rawArcMatch (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyNatEq (b.comp f) (c.comp f)) (polyNatEq (b.comp b) (c.comp b))
  have labels : IsPolyTime fun s => rawSides (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNotB (polyNatEq (f.comp f) b))
      (polyNatEq (f.comp b) (r.comp b)))
      (combine (· != ·) (polyHead (f.comp c)) (polyHead (r.comp c)))
  have outer : IsPolyTime fun s => allF rawSides (afterFrame s) (firstFrame s) :=
    polyAllF labels r f
  exact combine Bool.and (polyNatEq (hx.comp f) (hy.comp f))
    (combine Bool.and (polyNatEq (hx.comp c) (hy.comp c))
      (combine Bool.and (polyAll2 pair e e (hy.comp b))
        (polyAllF (P := fun es a => allF rawSides a es) outer e e)))

/-! ### Composing the two verifiers -/

-- A short combined witness need not have a short enough second part. Check that bound
-- explicitly before using soundness of the ordered verifier.
private def verifyParent (p : Polynomial ℕ) (V : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  let y := firstFrame q.2
  let w := afterFrame q.2
  (bitDecode (α := InstanceC) q.1).isSome && (sidesCheck q.1 y &&
    (decide (w.length ≤ p.eval y.length) && V (y, w)))

private theorem polyVerifyParent (p : Polynomial ℕ) {V : Bits × Bits → Bool} (hV : IsPolyTime V) :
    IsPolyTime (verifyParent p V) := by
  have arc : PolyDecodable EdgeC :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_bool)
  have inst : PolyDecodable InstanceC := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list arc) polyDecodable_nat)
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have cert := polyAfterFrame.comp unframe
  have y := cert.comp polyFirstFrame
  have w := cert.comp polyAfterFrame
  have len := (polyPair (y.comp (polySize p)) w).comp polyLengthLe
  have test := combine Bool.and (inst _ x) (combine Bool.and (polySidesCheck x y)
    (combine Bool.and len ((polyPair y w).comp hV)))
  refine polyFromRaw test ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    List.length_replicate, verifyParent]

/-- **COMMUTATIVE CODE GENERATION WITH UNLIMITED REGISTERS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem commutativeCodeGenerationUnlimitedRegisters_mem_NP :
    commutativeCodeGenerationUnlimitedRegistersDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, V, hV, accept⟩ := codeGenerationWithUnlimitedRegisters_mem_NP
  refine ⟨2 * Polynomial.X + 1 + p, verifyParent p V, polyVerifyParent p hV, fun x => ?_⟩
  cases hx : bitDecode (α := InstanceC) x with
  | none => simp [commutativeCodeGenerationUnlimitedRegistersDec, hx, verifyParent]
  | some i =>
    simp only [commutativeCodeGenerationUnlimitedRegistersDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨d, hd⟩ := commToParent hf
      obtain ⟨y, hlen, hy⟩ := orientLength hx d
      have yes : codeGenerationWithUnlimitedRegistersDec y = true := by
        simp only [codeGenerationWithUnlimitedRegistersDec, hy, decide_eq_true_eq]
        exact ⟨orientWF hi d, hd⟩
      obtain ⟨w, hw, hv⟩ := (accept y).mp yes
      have ok := (sidesCheck_iff hx hy).mpr ⟨rfl, rfl, orientEdges i d, hi.2.2.2.2.1⟩
      refine ⟨delimit y ++ w, ?_, ?_⟩
      · simpa [length_delimit, hlen] using Nat.add_le_add_left hw (2 * y.length + 1)
      · simp [verifyParent, hx, hw, ok, hv]
    · rintro ⟨c, _, hc⟩
      simp only [verifyParent, Bool.and_eq_true, decide_eq_true_eq] at hc
      have yes := (accept (firstFrame c)).mpr ⟨afterFrame c, hc.2.2⟩
      cases hy : bitDecode (α := InstanceC) (firstFrame c) with
      | none => simp [codeGenerationWithUnlimitedRegistersDec, hy] at yes
      | some j =>
        simp only [codeGenerationWithUnlimitedRegistersDec, hy, decide_eq_true_eq] at yes
        obtain ⟨n, E, k⟩ := i
        obtain ⟨m, F, l⟩ := j
        obtain ⟨he, hb, hm, hl⟩ := (sidesCheck_iff hx hy).mp hc.2.1
        change n = m at he
        change k = l at hb
        subst m l
        exact parentToComm hm hl yes.1 yes.2

end MetaMathlibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegisters
