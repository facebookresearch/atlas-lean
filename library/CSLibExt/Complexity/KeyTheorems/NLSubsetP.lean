/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.ConfigurationGraph
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Composition

/-!
# NL is contained in P

In `MetaMathlibExt.Complexity.KeyTheorems.NLSubsetP.nl_subset_p`, a deterministic search explores
the reachable configurations of a logarithmic-space machine. It retains only paths whose output
can still be the single bit `true`. The space bound gives polynomially many reachable
configurations, so the search uses a polynomial-size buffer and polynomially many iterations.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.NLSubsetP

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open BitstringEncoding Computability Turing

open PHCollapse (polyConst polySize polyLengthLe)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.ZipXor

noncomputable section

private abbrev Word := List Bool

private def frames (ws : List Word) : Word := ws.flatMap delimit

@[simp] private theorem frames_cons (w : Word) (ws : List Word) :
    frames (w :: ws) = delimit w ++ frames ws := rfl

@[simp] private theorem frames_append (xs ys : List Word) :
    frames (xs ++ ys) = frames xs ++ frames ys := by simp [frames]

private def fieldAt : ℕ → Word → Word
  | 0 => firstFrame
  | n + 1 => fieldAt n ∘ afterFrame

private theorem polyFieldAt (n : ℕ) : IsPolyTime (fieldAt n) := by
  induction n with
  | zero => exact polyFirstFrame
  | succ n ih => exact polyAfterFrame.comp ih

@[simp] private theorem fieldAt_frames (n : ℕ) (xs : List Word) :
    fieldAt n (frames xs) = xs[n]?.getD [] := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs => simp [fieldAt]
  | succ n ih =>
    cases xs with
    | nil =>
      change fieldAt n (frames []) = []
      exact ih []
    | cons x xs => simp [fieldAt, ih]

private theorem polyFrameList {xs : List (Word → Word)}
    (h : ∀ f ∈ xs, IsPolyTime f) : IsPolyTime fun x => frames (xs.map (· x)) := by
  induction xs with
  | nil => exact polyConst []
  | cons f fs ih =>
    exact polyPack (h f (by simp)) (ih (fun g hg => h g (by simp [hg])))

private theorem polyIdentity : IsPolyTime (id : Word → Word) := by
  let step (_ : Unit) (b : Bool) : Unit × Word := ((), [b])
  have he : scan step (fun _ => []) () = id := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih =>
      change b :: scan step (fun _ => []) () x = b :: x
      exact congrArg (b :: ·) ih
  rw [← he]
  exact polyScan _ _ _

private theorem polyBoolConst (b : Bool) : IsPolyTime (fun _ : Word => b) :=
  PHCollapse.polyDecode (polyConst (bitEncode b))

private def same (x y : Word) : Bool :=
  decide (x.length ≤ y.length) && decide (y.length ≤ x.length) &&
    !(List.zipWith xor x y).any id

private theorem same_eq (x y : Word) : same x y = true ↔ x = y := by
  simp only [same, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hxy, hyx⟩, h⟩
    have hl := Nat.le_antisymm hxy hyx
    clear hxy hyx
    induction x generalizing y with
    | nil => simpa using hl.symm
    | cons a x ih =>
      cases y with
      | nil => simp at hl
      | cons b y =>
        have hb : a = b ∧ (List.zipWith xor x y).any id = false := by
          cases a <;> cases b <;> simp_all
        exact congrArg₂ List.cons hb.1 (ih y hb.2 (Nat.succ.inj hl))
  · rintro rfl
    refine ⟨⟨le_rfl, le_rfl⟩, ?_⟩
    induction x with
    | nil => rfl
    | cons a xs _ => cases a <;> simp

private theorem polyAnyTrue : IsPolyTime (fun x : Word => x.any id) := by
  let step (q b : Bool) : Bool × Word := (q || b, [])
  have h (q : Bool) (x : Word) : scan step (fun b => [b]) q x = [q || x.any id] := by
    induction x generalizing q with
    | nil => cases q <;> rfl
    | cons b xs ih => simp [scan, step, ih, Bool.or_assoc]
  apply PHCollapse.polyDecode
  change IsPolyTime (fun x : Word => [x.any id])
  have he : scan step (fun b => [b]) false = fun x => [x.any id] :=
    funext fun x => by simpa only [Bool.false_or] using h false x
  rw [← he]
  exact polyScan _ _ _

private theorem polySame {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => same (f s) (g s) := by
  exact ((polyPair hg hf).comp polyLengthLe).combine Bool.and
    ((polyPair hf hg).comp polyLengthLe) |>.combine Bool.and
    (polyNotB (((polyPair hf hg).comp isPolyTime_zipWith_xor).comp polyAnyTrue))

private def crop (x : Word) (n : ℕ) : Word := x.take n

private theorem polyCrop {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => crop (f x) (g x).length := by
  have he (x : Word) (n : ℕ) : List.zipWith xor x (List.replicate n false) = crop x n := by
    induction n generalizing x with
    | zero => simp [crop]
    | succ n ih =>
      cases x with
      | nil => simp [crop]
      | cons b x => simp [crop, List.replicate_succ, ih x, crop]
  have hz : IsPolyTime (fun x => List.replicate (g x).length false) := by
    simpa only [Function.comp_def, Polynomial.eval_X] using hg.comp (polySize Polynomial.X)
  simpa [Function.comp_def, he] using
    (polyPair hf hz).comp isPolyTime_zipWith_xor

private def pad (n : ℕ) (x : Word) : Word :=
  crop (delimit x ++ List.replicate n false) n

@[simp] private theorem length_pad (n : ℕ) (x : Word) : (pad n x).length = n := by
  simp [pad, crop]

private theorem firstFrame_pad {n : ℕ} {x : Word} (h : (delimit x).length ≤ n) :
    firstFrame (pad n x) = x := by
  simp [pad, crop, List.take_append, List.take_of_length_le h]

private theorem polyPad {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => pad (g x).length (f x) := by
  have hz : IsPolyTime (fun x => List.replicate (g x).length false) := by
    simpa only [Function.comp_def, Polynomial.eval_X] using hg.comp (polySize Polynomial.X)
  exact polyCrop (polyPack hf hz) hg

private structure Rule where
  enabled : Word → Bool
  target : Word → Word

private def Rule.Poly (r : Rule) : Prop := IsPolyTime r.enabled ∧ IsPolyTime r.target

private def edge (rs : List Rule) (u v : Word) : Prop :=
  ∃ r ∈ rs, r.enabled u = true ∧ r.target u = v

-- The lists contain all discovered vertices and the vertices still to process, respectively.
private abbrev SearchState := List Word × List Word

private def insert (v : Word) (s : SearchState) : SearchState :=
  if v ∈ s.1 then s else (v :: s.1, v :: s.2)

private def expand (u : Word) : List Rule → SearchState → SearchState
  | [], s => s
  | r :: rs, s => expand u rs (if r.enabled u then insert (r.target u) s else s)

private def searchStep (rs : List Rule) (s : SearchState) : SearchState :=
  match s.2 with
  | [] => s
  | u :: todo => expand u rs (s.1, todo)

private def encodeSearch (s : SearchState) : Word := delimit (frames s.1) ++ frames s.2

private def rawInsert (r : Rule) (x : Word) : Word :=
  let u := firstFrame x
  let v := r.target u
  let rest := afterFrame x
  let seen := firstFrame rest
  if r.enabled u && !(anyF same v seen) then
    delimit u ++ (delimit (delimit v ++ seen) ++ (delimit v ++ afterFrame rest))
  else x

private theorem polyRawInsert {r : Rule} (hr : r.Poly) : IsPolyTime (rawInsert r) := by
  have hv := polyFirstFrame.comp hr.2
  have hs := polyAfterFrame.comp polyFirstFrame
  have ht := polyAfterFrame.comp polyAfterFrame
  have hm : IsPolyTime (fun x => anyF same (r.target (firstFrame x))
      (firstFrame (afterFrame x))) := polyAnyF (polySame polyFirstFrame polyAfterFrame) hv hs
  exact polyIte ((polyFirstFrame.comp hr.1).combine Bool.and (polyNotB hm))
    (polyPack polyFirstFrame (polyPack (polyPack hv hs) (polyPack hv ht))) polyIdentity

private theorem anyF_same (v : Word) (ws : List Word) :
    anyF same v (frames ws) = decide (v ∈ ws) := by
  rw [Bool.eq_iff_iff]
  have hframes : frames ws = (ws.map delimit).flatten := by simp [frames, List.flatMap]
  rw [hframes, anyF, undelimitBlocks_flatten_delimit]
  simp only [List.any_eq_true, same_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro h
    exact ⟨v, h, rfl⟩

private theorem rawInsert_encode (r : Rule) (u : Word) (s : SearchState) :
    rawInsert r (delimit u ++ encodeSearch s) =
      delimit u ++ encodeSearch (if r.enabled u then insert (r.target u) s else s) := by
  cases h : r.enabled u <;> by_cases hm : r.target u ∈ s.1 <;>
    simp [rawInsert, encodeSearch, anyF_same, insert, h, hm]

private def rawExpand (rs : List Rule) (x : Word) : Word :=
  rs.foldl (fun z r => rawInsert r z) x

private theorem polyRawExpand (rs : List Rule) (hr : ∀ r ∈ rs, r.Poly) :
    IsPolyTime (rawExpand rs) := by
  induction rs with
  | nil => exact polyIdentity
  | cons r rs ih =>
    exact (polyRawInsert (hr r (by simp))).comp (ih fun r' h => hr r' (by simp [h]))

private theorem rawExpand_encode (rs : List Rule) (u : Word) (s : SearchState) :
    rawExpand rs (delimit u ++ encodeSearch s) = delimit u ++ encodeSearch (expand u rs s) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [rawExpand, List.foldl_cons, rawInsert_encode, expand]
    exact ih _

private def rawStep (rs : List Rule) (x : Word) : Word :=
  let todo := afterFrame x
  if todo.isEmpty then x else
    afterFrame (rawExpand rs (delimit (firstFrame todo) ++
      (delimit (firstFrame x) ++ afterFrame todo)))

private theorem polyRawStep (rs : List Rule) (hr : ∀ r ∈ rs, r.Poly) :
    IsPolyTime (rawStep rs) :=
  polyIte (polyAfterFrame.comp polyIsEmpty) polyIdentity
    ((polyPack (polyAfterFrame.comp polyFirstFrame)
      (polyPack polyFirstFrame (polyAfterFrame.comp polyAfterFrame))).comp
        ((polyRawExpand rs hr).comp polyAfterFrame))

@[simp] private theorem firstFrame_single (w : Word) : firstFrame (delimit w) = w := by
  simpa only [List.append_nil] using firstFrame_delimit w []

@[simp] private theorem afterFrame_single (w : Word) : afterFrame (delimit w) = [] := by
  simpa only [List.append_nil] using afterFrame_delimit w []

@[simp] private theorem frames_nil : frames [] = [] := rfl

private theorem rawStep_encode (rs : List Rule) (s : SearchState) :
    rawStep rs (encodeSearch s) = encodeSearch (searchStep rs s) := by
  rcases s with ⟨seen, _ | ⟨u, todo⟩⟩
  · simp [rawStep, encodeSearch, searchStep]
  · have hn : (delimit u ++ frames todo).isEmpty = false := by cases u <;> rfl
    have he : rawStep rs (encodeSearch (seen, u :: todo)) =
        afterFrame (rawExpand rs (delimit u ++ encodeSearch (seen, todo))) := by
      simp [rawStep, encodeSearch, hn]
    rw [he, rawExpand_encode, afterFrame_delimit]
    rfl

private def tick (rs : List Rule) (x : Word) : Word :=
  pad x.length (rawStep rs (firstFrame x))

private theorem polyTick (rs : List Rule) (hr : ∀ r ∈ rs, r.Poly) : IsPolyTime (tick rs) :=
  polyPad (polyFirstFrame.comp (polyRawStep rs hr)) polyIdentity

private theorem tick_encode {rs : List Rule} {n : ℕ} {s : SearchState}
    (h : (delimit (encodeSearch s)).length ≤ n) :
    tick rs (pad n (encodeSearch s)) = pad n (encodeSearch (searchStep rs s)) := by
  rw [tick, length_pad, firstFrame_pad h, rawStep_encode]

private theorem tick_iterate {rs : List Rule} {n : ℕ} {s : SearchState}
    (h : ∀ i, (delimit (encodeSearch ((searchStep rs)^[i] s))).length ≤ n) (i : ℕ) :
    (tick rs)^[i] (pad n (encodeSearch s)) =
      pad n (encodeSearch ((searchStep rs)^[i] s)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, tick_encode (h i)]

private def WellFormed (s : SearchState) : Prop :=
  s.1.Nodup ∧ s.2.Nodup ∧ s.2 ⊆ s.1

private theorem expand_spec (u : Word) (rs : List Rule) (s : SearchState) (hs : WellFormed s) :
    let t := expand u rs s
    WellFormed t ∧
      (∀ v, v ∈ t.1 ↔ v ∈ s.1 ∨ edge rs u v) ∧
      (∀ v, v ∈ t.2 ↔ v ∈ s.2 ∨ (v ∉ s.1 ∧ edge rs u v)) ∧
      t.1.length + s.2.length = s.1.length + t.2.length := by
  induction rs generalizing s with
  | nil => simp [expand, edge, hs]
  | cons r rs ih =>
    let s' := if r.enabled u then insert (r.target u) s else s
    have h₁ : ∀ v, v ∈ s'.1 ↔ v ∈ s.1 ∨ (r.enabled u = true ∧ r.target u = v) := by
      intro v
      cases h : r.enabled u <;> by_cases hm : r.target u ∈ s.1 <;>
        simp only [s', h, Bool.false_eq_true, false_and, true_and, or_false, ↓reduceIte,
          insert, hm, List.mem_cons] <;> grind
    have h₂ : ∀ v, v ∈ s'.2 ↔ v ∈ s.2 ∨
        (v ∉ s.1 ∧ r.enabled u = true ∧ r.target u = v) := by
      intro v
      cases h : r.enabled u <;> by_cases hm : r.target u ∈ s.1 <;>
        simp only [s', h, Bool.false_eq_true, false_and, and_false, true_and, or_false,
          ↓reduceIte, insert, hm, List.mem_cons] <;> grind
    have h₃ : s'.1.length + s.2.length = s.1.length + s'.2.length := by
      cases h : r.enabled u <;> by_cases hm : r.target u ∈ s.1 <;>
        simp [s', h, hm, insert, Nat.add_right_comm, Nat.add_assoc]
    have hs' : WellFormed s' := by
      rcases hs with ⟨hn, ht, hsub⟩
      cases h : r.enabled u
      · simpa only [s', h, Bool.false_eq_true, ↓reduceIte, WellFormed] using
          (⟨hn, ht, hsub⟩ : WellFormed s)
      · by_cases hm : r.target u ∈ s.1
        · simpa only [s', h, ↓reduceIte, insert, hm, WellFormed] using
            (⟨hn, ht, hsub⟩ : WellFormed s)
        · have hmt : r.target u ∉ s.2 := fun ht' => hm (hsub ht')
          simp only [s', h, ↓reduceIte, insert, hm, WellFormed, List.nodup_cons, hn, ht, hmt,
            not_false_eq_true, and_self, true_and]
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub hv)
    obtain ⟨hw, hseen, htodo, hlen⟩ := ih s' hs'
    change WellFormed (expand u rs s') ∧ _
    refine ⟨hw, fun v => ?_, fun v => ?_, ?_⟩
    · change v ∈ (expand u rs s').1 ↔ _
      rw [hseen, h₁]
      simp only [edge, List.mem_cons, exists_eq_or_imp]
      tauto
    · change v ∈ (expand u rs s').2 ↔ _
      rw [htodo, h₁, h₂]
      simp only [edge, List.mem_cons, exists_eq_or_imp]
      tauto
    · change (expand u rs s').1.length + s.2.length =
        s.1.length + (expand u rs s').2.length
      omega

private def SearchInvariant (rs : List Rule) (start : Word) (s : SearchState) : Prop :=
  WellFormed s ∧ start ∈ s.1 ∧
    (∀ u ∈ s.1, Relation.ReflTransGen (edge rs) start u) ∧
    (∀ u ∈ s.1, u ∉ s.2 → ∀ v, edge rs u v → v ∈ s.1)

private theorem searchInvariant_step {rs : List Rule} {start : Word} {s : SearchState}
    (h : SearchInvariant rs start s) : SearchInvariant rs start (searchStep rs s) := by
  rcases s with ⟨seen, _ | ⟨u, todo⟩⟩
  · exact h
  rcases h with ⟨⟨hn, ht, hsub⟩, hstart, hreach, hclosed⟩
  have hwt : WellFormed (seen, todo) :=
    ⟨hn, (List.nodup_cons.mp ht).2, fun _ hv => hsub (by simp [hv])⟩
  have hu : u ∈ seen := hsub (by simp)
  obtain ⟨hw, hs, hp, _⟩ := expand_spec u rs (seen, todo) hwt
  change SearchInvariant rs start (expand u rs (seen, todo))
  refine ⟨hw, (hs _).2 (Or.inl hstart), fun v hv => ?_, fun v hv hnv w hvw => ?_⟩
  · rcases (hs v).1 hv with hm | hr
    · exact hreach v hm
    · exact (hreach u hu).tail hr
  · have hvt : v ∉ todo := fun hm => hnv ((hp v).2 (Or.inl hm))
    have hvs : v ∈ seen := by
      by_contra hn
      exact hnv ((hp v).2 (Or.inr ⟨hn, ((hs v).1 hv).resolve_left hn⟩))
    apply (hs w).2
    by_cases hvu : v = u
    · exact Or.inr (hvu ▸ hvw)
    · exact Or.inl (hclosed v hvs (by simp [hvu, hvt]) w hvw)

private def startSearch (start : Word) : SearchState := ([start], [start])

private theorem searchInvariant_iterate (rs : List Rule) (start : Word) (i : ℕ) :
    SearchInvariant rs start ((searchStep rs)^[i] (startSearch start)) := by
  induction i with
  | zero => simp [SearchInvariant, startSearch, WellFormed, Relation.ReflTransGen.refl]
  | succ i ih => rw [Function.iterate_succ_apply']; exact searchInvariant_step ih

private theorem searchStep_progress {rs : List Rule} {s : SearchState} (hs : WellFormed s)
    (hne : s.2 ≠ []) :
    (searchStep rs s).1.length + s.2.length = s.1.length + (searchStep rs s).2.length + 1 := by
  rcases s with ⟨seen, _ | ⟨u, todo⟩⟩
  · exact (hne rfl).elim
  have hs' : WellFormed (seen, todo) :=
    ⟨hs.1, (List.nodup_cons.mp hs.2.1).2, fun _ h => hs.2.2 (by simp [h])⟩
  have he : (expand u rs (seen, todo)).1.length + todo.length =
      seen.length + (expand u rs (seen, todo)).2.length := (expand_spec u rs _ hs').2.2.2
  simp only [searchStep, List.length_cons]
  change (expand u rs (seen, todo)).1.length + (todo.length + 1) =
    seen.length + (expand u rs (seen, todo)).2.length + 1
  omega

private theorem search_finished {rs : List Rule} {start : Word} {n : ℕ}
    (hbound : ∀ i, ((searchStep rs)^[i] (startSearch start)).1.length ≤ n) :
    ((searchStep rs)^[n] (startSearch start)).2 = [] := by
  let s (i : ℕ) := (searchStep rs)^[i] (startSearch start)
  have hsucc (i : ℕ) : s (i + 1) = searchStep rs (s i) := Function.iterate_succ_apply' ..
  have hlen : ∀ i, (s i).2 ≠ [] → (s i).1.length = (s i).2.length + i := by
    intro i
    induction i with
    | zero => simp [s, startSearch]
    | succ i ih =>
      intro hne
      have hp : (s i).2 ≠ [] := by
        intro he
        rw [hsucc, searchStep, he] at hne
        exact hne he
      have h := searchStep_progress (rs := rs) (searchInvariant_iterate rs start i).1 hp
      change (searchStep rs (s i)).1.length + (s i).2.length =
        (s i).1.length + (searchStep rs (s i)).2.length + 1 at h
      have hi := ih hp
      rw [← hsucc] at h
      omega
  by_contra hn
  have h := hlen n hn
  have hpos : 0 < (s n).2.length := List.length_pos_iff.mpr hn
  have hb : (s n).1.length ≤ n := hbound n
  omega

private theorem mem_search_iff {rs : List Rule} {start v : Word} {n : ℕ}
    (hend : ((searchStep rs)^[n] (startSearch start)).2 = []) :
    v ∈ ((searchStep rs)^[n] (startSearch start)).1 ↔
      Relation.ReflTransGen (edge rs) start v := by
  obtain ⟨_, hstart, hreach, hclosed⟩ := searchInvariant_iterate rs start n
  refine ⟨hreach v, fun h => ?_⟩
  induction h with
  | refl => exact hstart
  | tail _ hstep ih => exact hclosed _ ih (by simp [hend]) _ hstep

private def acceptSearch (accept : Word → Bool) (x : Word) : Bool :=
  anyF (fun _ => accept) [] (firstFrame (firstFrame x))

private theorem polyAcceptSearch {accept : Word → Bool} (ha : IsPolyTime accept) :
    IsPolyTime (acceptSearch accept) :=
  polyAnyF (polyAfterFrame.comp ha) (polyConst []) (polyFirstFrame.comp polyFirstFrame)

private theorem acceptSearch_encode {accept : Word → Bool} {n : ℕ} {s : SearchState}
    (h : (delimit (encodeSearch s)).length ≤ n) :
    acceptSearch accept (pad n (encodeSearch s)) = true ↔ ∃ v ∈ s.1, accept v = true := by
  rw [acceptSearch, firstFrame_pad h, encodeSearch, firstFrame_delimit]
  have hframes : frames s.1 = (s.1.map delimit).flatten := by simp [frames, List.flatMap]
  rw [hframes, anyF, undelimitBlocks_flatten_delimit]
  simp [List.any_eq_true]

private theorem polyReachability (rs : List Rule) (hr : ∀ r ∈ rs, r.Poly)
    (start : Word → Word) (hi : IsPolyTime start)
    (accept : Word → Bool) (ha : IsPolyTime accept)
    (p : Polynomial ℕ)
    (hb : ∀ x i, ((searchStep rs)^[i] (startSearch (start x))).1.length ≤ p.eval x.length)
    (hf : ∀ x i, (delimit (encodeSearch ((searchStep rs)^[i] (startSearch (start x))))).length ≤
      p.eval x.length)
    (L : DecisionProblem) (hL : ∀ x,
      L x = true ↔ ∃ v, Relation.ReflTransGen (edge rs) (start x) v ∧ accept v = true) :
    IsPolyTime L := by
  let init (x : Word) := pad (p.eval x.length) (encodeSearch (startSearch (start x)))
  have hinit : IsPolyTime init := by
    have hstart : IsPolyTime fun x => delimit (start x) := hi.comp polyDelimit
    simpa [init, encodeSearch, startSearch, frames, Function.comp_def] using
      polyPad (polyPack hstart hstart) (polySize p)
  have hiter := IsPolyTime.iterate (polyTick rs hr) 0 (fun x => by
    simp [tick, length_bitEncode_bits])
  convert (hinit.comp hiter).comp (polyAcceptSearch ha) using 1
  funext x
  symm
  let d := (bitEncode (init x)).length + 1
  have hd : p.eval x.length ≤ d := by
    simp [d, init, length_bitEncode_bits]
    omega
  have he := search_finished (rs := rs) (start := start x) (n := d)
    (fun i => (hb x i).trans hd)
  simp only [Function.comp_apply]
  change acceptSearch accept ((tick rs)^[d] (init x)) = L x
  change acceptSearch accept
    ((tick rs)^[d] (pad (p.eval x.length) (encodeSearch (startSearch (start x))))) = L x
  rw [Bool.eq_iff_iff, hL, tick_iterate (hf x), acceptSearch_encode (hf x d)]
  constructor
  · rintro ⟨v, hv, ha'⟩
    exact ⟨v, (mem_search_iff he).mp hv, ha'⟩
  · rintro ⟨v, hv, ha'⟩
    exact ⟨v, (mem_search_iff he).mpr hv, ha'⟩

/-! ### Tape encodings -/

private abbrev Symbol := Option Bool
private abbrev TapeView := List Symbol × List Symbol

private def symbolBits (b : Symbol) : Word := b.toList

private def tapeBits (v : TapeView) : Word :=
  delimit (frames (v.1.map symbolBits)) ++ frames (v.2.map symbolBits)

private def viewAt (l : List Symbol) (i : ℕ) : TapeView := ((l.take i).reverse, l.drop i)

private theorem viewAt_append (l r : List Symbol) :
    viewAt (l ++ r) l.length = (l.reverse, r) := by
  simp [viewAt]

private def shiftView (m : SignType) (v : TapeView) : TapeView :=
  match m with
  | .zero => v
  | .neg => match v.1 with
    | [] => v
    | a :: l => (l, a :: v.2)
  | .pos => match v.2 with
    | a :: b :: r => (a :: v.1, b :: r)
    | _ => v

private def writeView (b : Option Symbol) (v : TapeView) : TapeView :=
  match b with
  | none => v
  | some a => (v.1, a :: v.2.tail)

private def shiftBits (m : SignType) (z : Word) : Word :=
  let l := firstFrame z
  let r := afterFrame z
  match m with
  | .zero => z
  | .neg => if l.isEmpty then z else
      delimit (afterFrame l) ++ (delimit (firstFrame l) ++ r)
  | .pos => if (afterFrame r).isEmpty then z else
      delimit (delimit (firstFrame r) ++ l) ++ afterFrame r

private theorem polyShiftBits (m : SignType) : IsPolyTime (shiftBits m) := by
  let l := polyFirstFrame
  let r := polyAfterFrame
  cases m with
  | zero => exact polyIdentity
  | neg =>
    exact polyIte (l.comp polyIsEmpty) polyIdentity
      (polyPack (l.comp r) (polyPack (l.comp l) r))
  | pos =>
    exact polyIte ((r.comp r).comp polyIsEmpty) polyIdentity
      (polyPack (polyPack (r.comp l) l) (r.comp r))

private def writeBits (b : Option Symbol) (z : Word) : Word :=
  match b with
  | none => z
  | some a => delimit (firstFrame z) ++ (delimit (symbolBits a) ++ afterFrame (afterFrame z))

private theorem polyWriteBits (b : Option Symbol) : IsPolyTime (writeBits b) := by
  cases b with
  | none => exact polyIdentity
  | some a =>
    exact polyPack polyFirstFrame
      (polyPack (polyConst (symbolBits a)) (polyAfterFrame.comp polyAfterFrame))

@[simp] private theorem delimit_ne_nil (w : Word) : delimit w ≠ [] := by
  cases w <;> simp [delimit]

private theorem shiftBits_tapeBits (m : SignType) (v : TapeView) :
    shiftBits m (tapeBits v) = tapeBits (shiftView m v) := by
  rcases v with ⟨l, r⟩
  cases m with
  | zero => rfl
  | neg =>
    cases l <;> simp [shiftBits, shiftView, tapeBits]
  | pos =>
    rcases r with _ | ⟨a, _ | ⟨b, r⟩⟩ <;>
      simp [shiftBits, shiftView, tapeBits]

private theorem writeBits_tapeBits (b : Option Symbol) (v : TapeView) :
    writeBits b (tapeBits v) = tapeBits (writeView b v) := by
  rcases v with ⟨l, _ | ⟨a, r⟩⟩ <;> cases b <;> simp [tapeBits, writeBits, writeView]

private def readBits (z : Word) : Word := firstFrame (afterFrame z)

private theorem polyReadBits : IsPolyTime readBits := polyAfterFrame.comp polyFirstFrame

private theorem readBits_tapeBits (v : TapeView) :
    readBits (tapeBits v) = symbolBits (v.2.headD none) := by
  rcases v with ⟨l, r⟩
  cases r <;> simp [readBits, tapeBits, symbolBits]

private def moveIndex (n i : ℕ) (m : SignType) : ℕ :=
  match m with
  | .zero => i
  | .neg => i - 1
  | .pos => min (i + 1) (n - 1)

private theorem shift_viewAt (l : List Symbol) (i : ℕ) (m : SignType) (h : i < l.length) :
    shiftView m (viewAt l i) = viewAt l (moveIndex l.length i m) := by
  have hsplit := List.take_append_drop i l
  generalize hleft : l.take i = left at hsplit
  generalize hright : l.drop i = right at hsplit
  have hlen : left.length = i := by simp [← hleft, Nat.min_eq_left h.le]
  rw [← hsplit, ← hlen]
  rw [viewAt_append]
  cases m with
  | zero => exact (viewAt_append left right).symm
  | neg =>
    induction left using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a =>
      change shiftView .neg ((l ++ [a]).reverse, right) =
        viewAt (l ++ [a] ++ right) (moveIndex _ (l ++ [a]).length .neg)
      rw [List.append_assoc]
      simp [shiftView, moveIndex, viewAt_append]
  | pos =>
    rcases right with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp_all
    · simp [shiftView, moveIndex, viewAt_append]
    · have he : min (left.length + 1) ((left ++ a :: b :: r).length - 1) =
          (left ++ [a]).length := by
        simp
      rw [moveIndex, he,
        show left ++ a :: b :: r = (left ++ [a]) ++ b :: r by simp [List.append_assoc],
        viewAt_append]
      simp [shiftView]

private theorem write_viewAt (l : List Symbol) (i : ℕ) (b : Symbol) (h : i < l.length) :
    writeView (some b) (viewAt l i) = viewAt (l.set i b) i := by
  have hs := List.take_append_drop i l
  generalize ht : l.take i = left at hs
  have hl : left.length = i := by simp [← ht, Nat.min_eq_left h.le]
  obtain ⟨a, r, hr⟩ : ∃ a r, l.drop i = a :: r := by
    cases he : l.drop i with
    | nil => have hh := congrArg List.length he; simp at hh; omega
    | cons a r => exact ⟨a, r, rfl⟩
  rw [hr] at hs
  rw [← hl, ← hs, viewAt_append, List.set_append_right _ _ le_rfl]
  simp [writeView, viewAt_append]

private def inputWord (x : Word) : List Symbol := none :: x.map some ++ [none]

@[simp] private theorem length_inputWord (x : Word) : (inputWord x).length = x.length + 2 := by
  simp [inputWord, Nat.add_comm, Nat.add_left_comm]

private theorem headD_drop {α : Type} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    (l.drop i).headD d = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

private theorem input_read {k : ℕ} {S : Type} {x : Word} (c : Cfg k Bool S x) :
    (viewAt (inputWord x) c.inputPos.val).2.headD none = c.inputSymbol := by
  let i := c.inputPos.val
  have hi : i < x.length + 2 := c.inputPos.isLt
  change (List.drop i (inputWord x)).headD none = c.inputSymbol
  by_cases h0 : i = 0
  · rw [h0]
    exact (inputSymbol_eq_none_of_boundary (Or.inl h0)).symm
  by_cases ht : i = x.length + 1
  · rw [inputSymbol_eq_none_of_boundary (Or.inr ht), ht]
    simp [inputWord]
  · have hh : i - 1 < x.length := by omega
    rw [inputSymbolInner (i - 1) (by change i = _; omega) hh]
    have hd : List.drop i (inputWord x) = List.drop (i - 1) (x.map some ++ [none]) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      rfl
    rw [hd, headD_drop _ _ _ (by simp; omega), List.getElem_append_left (by simpa using hh)]
    simp

private def workWord {k : ℕ} {S : Type} {x : Word} (w : ℕ) (c : Cfg k Bool S x) (i : Fin k) :
    List Symbol :=
  List.ofFn fun j : Fin (2 * w + 1) => c.workTapes i ((j.val : ℤ) - w)

private def workIndex {k : ℕ} {S : Type} {x : Word} (w : ℕ) (c : Cfg k Bool S x) (i : Fin k) :
    ℕ := (c.workTapePos i + w).toNat

private theorem workIndex_bounds {k : ℕ} {S : Type} {x : Word} {w : ℕ}
    {c : Cfg k Bool S x} {i : Fin k} (h : (c.workTapePos i).natAbs ≤ w) :
    ((workIndex w c i : ℕ) : ℤ) - w = c.workTapePos i ∧ workIndex w c i < 2 * w + 1 := by
  simp only [workIndex]
  omega

/-! ### Compiling transitions -/

private def stateBits {S : Type} [Fintype S] (s : Option S) : Word :=
  bitEncode (Fintype.equivFin (Option S) s).val

private theorem stateBits_injective {S : Type} [Fintype S] :
    Function.Injective (stateBits (S := S)) := by
  intro a b h
  apply (Fintype.equivFin (Option S)).injective
  apply Fin.ext
  have he := congrArg (bitDecode (α := ℕ)) h
  change bitDecode (bitEncode ((Fintype.equivFin (Option S) a).val)) =
    bitDecode (bitEncode ((Fintype.equivFin (Option S) b).val)) at he
  simpa only [bitDecode_bitEncode, Option.some.injEq] using he

private theorem symbolBits_injective : Function.Injective symbolBits := by
  intro a b h
  cases a <;> cases b <;> simp_all [symbolBits]

private def outputBits (out : Word) : Word := [decide (out = [true])]

private def liveOutput (out : Word) : Prop := out = [] ∨ out = [true]

private def permitsOutput (b : Symbol) (flag : Word) : Bool :=
  match b with
  | none => true
  | some true => same flag [false]
  | some false => false

private def nextOutput (b : Symbol) (flag : Word) : Word :=
  if b.isSome then [true] else flag

private theorem permitsOutput_spec (b : Symbol) (out : Word) (h : liveOutput out) :
    permitsOutput b (outputBits out) = true ↔ liveOutput (out ++ b.toList) := by
  rcases h with rfl | rfl
  all_goals
    cases b with
    | none => simp [permitsOutput, liveOutput]
    | some b => cases b <;> simp [permitsOutput, liveOutput, outputBits, same]

private theorem nextOutput_spec (b : Symbol) (out : Word) (hl : liveOutput out)
    (h : permitsOutput b (outputBits out) = true) :
    nextOutput b (outputBits out) = outputBits (out ++ b.toList) := by
  rcases hl with rfl | rfl
  all_goals
    cases b with
    | none => rfl
    | some b => cases b <;> simp [permitsOutput, same, nextOutput, outputBits] at h ⊢

private def configBits {k : ℕ} {S : Type} [Fintype S] {x : Word} (w : ℕ)
    (c : Cfg k Bool S x) : Word :=
  frames ([stateBits c.state, outputBits c.output,
    tapeBits (viewAt (inputWord x) c.inputPos.val)] ++
    List.ofFn fun i : Fin k => tapeBits (viewAt (workWord w c i) (workIndex w c i)))

private def WorkFits {k : ℕ} {S : Type} {x : Word} (w : ℕ) (c : Cfg k Bool S x) : Prop :=
  ∀ i, (c.workTapePos i).natAbs ≤ w

private theorem state_configBits {k : ℕ} {S : Type} [Fintype S] {x : Word} (w : ℕ)
    (c : Cfg k Bool S x) : fieldAt 0 (configBits w c) = stateBits c.state := by
  simp only [configBits, fieldAt_frames, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, Option.getD_some]

private theorem output_configBits {k : ℕ} {S : Type} [Fintype S] {x : Word} (w : ℕ)
    (c : Cfg k Bool S x) : fieldAt 1 (configBits w c) = outputBits c.output := by
  simp only [configBits, fieldAt_frames, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

private theorem input_configBits {k : ℕ} {S : Type} [Fintype S] {x : Word} (w : ℕ)
    (c : Cfg k Bool S x) :
    fieldAt 2 (configBits w c) = tapeBits (viewAt (inputWord x) c.inputPos.val) := by
  simp only [configBits, fieldAt_frames, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

private theorem work_configBits {k : ℕ} {S : Type} [Fintype S] {x : Word} (w : ℕ)
    (c : Cfg k Bool S x) (i : Fin k) :
    fieldAt (3 + i.val) (configBits w c) =
      tapeBits (viewAt (workWord w c i) (workIndex w c i)) := by
  rw [configBits, fieldAt_frames, List.getElem?_append_right (by simp)]
  simp

private theorem work_read {k : ℕ} {S : Type} {x : Word} {w : ℕ} {c : Cfg k Bool S x}
    (h : WorkFits w c) (i : Fin k) :
    (viewAt (workWord w c i) (workIndex w c i)).2.headD none = c.workTapeSymbols i := by
  obtain ⟨he, hl⟩ := workIndex_bounds (h i)
  rw [viewAt, headD_drop _ _ _ (by simpa only [workWord, List.length_ofFn] using hl)]
  simp only [workWord, List.getElem_ofFn, Cfg.workTapeSymbols, he]

private theorem moveInputPos_val {n : ℕ} (i : Fin (n + 2)) (m : SignType) :
    (moveInputPos i m).val = moveIndex (n + 2) i.val m := by
  have he := val_moveInputPos_eq i m
  cases m <;> simp only [SignType.cast, moveIndex] at he ⊢ <;>
    have := i.isLt <;> omega

private theorem workIndex_apply {k : ℕ} {S : Type} {x : Word} {w : ℕ} {c : Cfg k Bool S x}
    (a : Action k Bool S) (h : WorkFits w c) (h' : WorkFits w (a.apply c)) (i : Fin k) :
    workIndex w (a.apply c) i = moveIndex (2 * w + 1) (workIndex w c i) (a.workTapes i).2 := by
  obtain ⟨he, hl⟩ := workIndex_bounds (h i)
  obtain ⟨he', hl'⟩ := workIndex_bounds (h' i)
  rw [Action.apply_workTapePos] at he'
  cases hm : (a.workTapes i).2 <;>
    simp only [hm, SignType.cast, moveIndex] at he' ⊢ <;> omega

private theorem workWord_apply {k : ℕ} {S : Type} {x : Word} {w : ℕ} {c : Cfg k Bool S x}
    (a : Action k Bool S) (h : WorkFits w c) (i : Fin k) :
    workWord w (a.apply c) i = match (a.workTapes i).1 with
      | none => workWord w c i
      | some b => (workWord w c i).set (workIndex w c i) b := by
  obtain ⟨he, hl⟩ := workIndex_bounds (h i)
  cases hw : (a.workTapes i).1 with
  | none => simp [workWord, Action.apply, hw]
  | some b =>
    apply List.ext_getElem
    · simp [workWord]
    · intro j hj hj'
      simp only [workWord, List.getElem_ofFn, List.getElem_set, Action.apply, hw]
      by_cases hji : j = workIndex w c i
      · subst j
        simp [he]
      · have hn : (j : ℤ) - w ≠ c.workTapePos i := by omega
        simp [hn, Ne.symm hji, Function.update_of_ne]

private structure Entry (k : ℕ) (S : Type) where
  state : S
  input : Symbol
  work : Fin k → Symbol
  action : Action k Bool S

private instance instFiniteEntry (k : ℕ) (S : Type) [Finite S] : Finite (Entry k S) := by
  let f (e : Entry k S) := (e.state, e.input, e.work, e.action.inputTape,
    e.action.workTapes, e.action.output, e.action.state)
  exact Finite.of_injective f (by
    rintro ⟨q, j, w, ⟨m, t, o, s⟩⟩ ⟨q', j', w', ⟨m', t', o', s'⟩⟩
    simp only [f, Prod.mk.injEq, and_imp]
    rintro rfl rfl rfl rfl rfl rfl rfl
    rfl)

private def entryMatches {k : ℕ} {S : Type} [Fintype S] (e : Entry k S) (z : Word) : Bool :=
  same (fieldAt 0 z) (stateBits (some e.state)) &&
    permitsOutput e.action.output (fieldAt 1 z) &&
    same (readBits (fieldAt 2 z)) (symbolBits e.input) &&
    (List.finRange k).all fun i =>
      same (readBits (fieldAt (3 + i.val) z)) (symbolBits (e.work i))

private theorem polyEntryMatches {k : ℕ} {S : Type} [Fintype S] (e : Entry k S) :
    IsPolyTime (entryMatches e) := by
  have hout : IsPolyTime (fun z => permitsOutput e.action.output (fieldAt 1 z)) := by
    cases h : e.action.output with
    | none => simpa [h, permitsOutput] using polyBoolConst true
    | some b =>
      cases b
      · simpa [h, permitsOutput] using polyBoolConst false
      · simpa [h, permitsOutput] using polySame (polyFieldAt 1) (polyConst [false])
  have hall (xs : List (Fin k)) :
      IsPolyTime (fun z => xs.all fun i =>
        same (readBits (fieldAt (3 + i.val) z)) (symbolBits (e.work i))) := by
    induction xs with
    | nil => exact polyBoolConst true
    | cons i xs ih => exact
      (polySame ((polyFieldAt _).comp polyReadBits) (polyConst _)).combine Bool.and ih
  exact (((polySame (polyFieldAt 0) (polyConst _)).combine Bool.and hout).combine Bool.and
    (polySame ((polyFieldAt 2).comp polyReadBits) (polyConst _))).combine Bool.and (hall _)

private def entryTarget {k : ℕ} {S : Type} [Fintype S] (e : Entry k S) (z : Word) : Word :=
  frames ([stateBits e.action.state, nextOutput e.action.output (fieldAt 1 z),
    shiftBits e.action.inputTape (fieldAt 2 z)] ++
    List.ofFn fun i : Fin k => shiftBits (e.action.workTapes i).2
      (writeBits (e.action.workTapes i).1 (fieldAt (3 + i.val) z)))

private theorem polyEntryTarget {k : ℕ} {S : Type} [Fintype S] (e : Entry k S) :
    IsPolyTime (entryTarget e) := by
  let out := fun z => nextOutput e.action.output (fieldAt 1 z)
  have ho : IsPolyTime out := by
    cases h : e.action.output
    · simpa [out, h, nextOutput] using polyFieldAt 1
    · simpa [out, h, nextOutput] using polyConst [true]
  let fs := [fun _ : Word => stateBits e.action.state, out,
    shiftBits e.action.inputTape ∘ fieldAt 2] ++
    List.ofFn fun i : Fin k => shiftBits (e.action.workTapes i).2 ∘
      writeBits (e.action.workTapes i).1 ∘ fieldAt (3 + i.val)
  have h : ∀ f ∈ fs, IsPolyTime f := by
    intro f hf
    simp only [fs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ofFn] at hf
    rcases hf with ((rfl | rfl | rfl) | ⟨i, rfl⟩)
    · exact polyConst _
    · exact ho
    · exact (polyFieldAt 2).comp (polyShiftBits _)
    · exact (polyFieldAt _).comp ((polyWriteBits _).comp (polyShiftBits _))
  convert polyFrameList h using 1
  funext z
  simp [entryTarget, fs, out, Function.comp_def, List.map_ofFn]

private theorem entryMatches_spec {k : ℕ} {S : Type} [Fintype S] {x : Word} {w : ℕ}
    {c : Cfg k Bool S x} (h : WorkFits w c) (e : Entry k S) :
    entryMatches e (configBits w c) = true ↔ c.state = some e.state ∧
      permitsOutput e.action.output (outputBits c.output) = true ∧
      c.inputSymbol = e.input ∧ c.workTapeSymbols = e.work := by
  simp only [entryMatches, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    state_configBits, output_configBits, input_configBits, work_configBits, readBits_tapeBits,
    input_read, work_read h, same_eq, stateBits_injective.eq_iff, symbolBits_injective.eq_iff]
  rw [funext_iff]
  tauto

private theorem entryTarget_spec {k : ℕ} {S : Type} [Fintype S] {x : Word} {w : ℕ}
    {c : Cfg k Bool S x} (e : Entry k S) (h : WorkFits w c) (h' : WorkFits w (e.action.apply c))
    (hlive : liveOutput c.output)
    (ho : permitsOutput e.action.output (outputBits c.output) = true) :
    entryTarget e (configBits w c) = configBits w (e.action.apply c) := by
  rw [entryTarget]
  simp only [output_configBits, input_configBits, work_configBits]
  rw [configBits]
  have hin : c.inputPos.val < (inputWord x).length := by
    rw [length_inputWord]
    exact c.inputPos.isLt
  simp only [Action.apply_state, Action.apply_output, Action.apply_inputPos,
    nextOutput_spec _ _ hlive ho, shiftBits_tapeBits, shift_viewAt _ _ _ hin,
    length_inputWord, moveInputPos_val]
  apply congrArg frames
  rw [List.append_cancel_left_eq, List.ofFn_inj]
  funext i
  simp only [writeBits_tapeBits, shiftBits_tapeBits]
  have hl : workIndex w c i < (workWord w c i).length := by
    simpa only [workWord, List.length_ofFn] using (workIndex_bounds (h i)).2
  rw [workIndex_apply e.action h h']
  cases hb : (e.action.workTapes i).1 with
  | none =>
    rw [workWord_apply e.action h i, hb, writeView, shift_viewAt _ _ _ hl]
    simp only [workWord, List.length_ofFn]
  | some b =>
    rw [workWord_apply e.action h i, hb, write_viewAt _ _ _ hl,
      shift_viewAt _ _ _ (by simpa using hl)]
    simp [workWord]

private noncomputable def table {k : ℕ} {S : Type} [Fintype S] (M : MultiTapeNTM k Bool S) :
    List (Entry k S) := by
  classical
  letI := Fintype.ofFinite (Entry k S)
  exact (Finset.univ.filter fun e => M.Tr e.state e.input e.work e.action).toList

private theorem mem_table {k : ℕ} {S : Type} [Fintype S] (M : MultiTapeNTM k Bool S)
    (e : Entry k S) : e ∈ table M ↔ M.Tr e.state e.input e.work e.action := by
  classical
  simp [table]

private def entryRule {k : ℕ} {S : Type} [Fintype S] (e : Entry k S) : Rule :=
  ⟨entryMatches e, entryTarget e⟩

private noncomputable def rules {k : ℕ} {S : Type} [Fintype S] (M : MultiTapeNTM k Bool S) :
    List Rule := (table M).map entryRule

private theorem polyRules {k : ℕ} {S : Type} [Fintype S] (M : MultiTapeNTM k Bool S) :
    ∀ r ∈ rules M, r.Poly := by
  intro r hr
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
  exact ⟨polyEntryMatches e, polyEntryTarget e⟩

/-! ### The initial configuration and correctness -/

-- A linear window is enough to store every reached configuration. The logarithmic
-- space bound will be used separately to count how many distinct configurations are reached.
private def width (a b n : ℕ) := a * (n + 1) + b

private def inputScan : Word → Word :=
  scan (fun (_ : Unit) z => ((), delimit [z])) (fun _ => [false]) ()

private theorem inputScan_eq (x : Word) :
    inputScan x = frames ((x.map some ++ [none]).map symbolBits) := by
  induction x with
  | nil => rfl
  | cons z x ih =>
    simpa only [inputScan, scan, List.map_cons, List.cons_append, frames_cons, symbolBits,
      Option.toList_some] using
      congrArg ((delimit [z]) ++ ·) ih

private def initialBits {k : ℕ} {S : Type} [Fintype S] (M : MultiTapeNTM k Bool S)
    (a b : ℕ) (x : Word) : Word :=
  let w := width a b x.length
  frames ([stateBits (some M.q₀), [false], delimit [false] ++ inputScan x] ++
    List.replicate k (delimit (List.replicate w false) ++ List.replicate (w + 1) false))

private theorem polyInitialBits {k : ℕ} {S : Type} [Fintype S] (M : MultiTapeNTM k Bool S)
    (a b : ℕ) : IsPolyTime (initialBits M a b) := by
  open Polynomial in
  let p : Polynomial ℕ := C a * (X + 1) + C b
  have hpad : IsPolyTime (fun x : Word => List.replicate (width a b x.length) false) := by
    simpa [p, width] using polySize p
  have hpad' : IsPolyTime (fun x : Word => List.replicate (width a b x.length + 1) false) := by
    simpa [p, width] using polySize (p + 1)
  let fields : List (Word → Word) :=
    [fun _ => stateBits (some M.q₀), fun _ => [false], fun x => delimit [false] ++ inputScan x] ++
    List.replicate k (fun x => delimit (List.replicate (width a b x.length) false) ++
      List.replicate (width a b x.length + 1) false)
  have hf : ∀ f ∈ fields, IsPolyTime f := by
    intro f hf
    rw [List.mem_append] at hf
    rcases hf with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact polyConst _
      · exact polyConst _
      · exact polyAppend (polyConst _) (polyScan _ _ _)
    · obtain rfl := List.eq_of_mem_replicate h
      exact polyPack hpad hpad'
  convert polyFrameList hf using 1
  funext x
  simp [initialBits, fields]

private theorem frames_blank (n : ℕ) :
    frames ((List.replicate n (none : Symbol)).map symbolBits) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false :: frames ((List.replicate n (none : Symbol)).map symbolBits) =
      false :: List.replicate n false
    exact congrArg (false :: ·) ih

private theorem initialBits_eq {k : ℕ} {S : Type} [Fintype S] (M : MultiTapeNTM k Bool S)
    (a b : ℕ) (x : Word) : initialBits M a b x = configBits (width a b x.length) (M.initCfg x) := by
  let w := width a b x.length
  have hwork (i : Fin k) : workWord w (M.initCfg x) i =
      List.replicate (2 * w + 1) none := List.ofFn_const _ _
  have hindex (i : Fin k) : workIndex w (M.initCfg x) i = w := by
    simp [workIndex, Cfg.init]
  have hu (i : Fin k) :
      tapeBits (viewAt (workWord w (M.initCfg x) i) (workIndex w (M.initCfg x) i)) =
        delimit (List.replicate w false) ++ List.replicate (w + 1) false := by
    rw [hwork, hindex]
    simp only [viewAt, List.take_replicate, Nat.min_eq_left (show w ≤ 2 * w + 1 by omega),
      List.reverse_replicate, List.drop_replicate, show 2 * w + 1 - w = w + 1 by omega,
      tapeBits, frames_blank]
  have hs : (M.initCfg x).state = some M.q₀ := rfl
  have ho : outputBits (M.initCfg x).output = [false] := rfl
  have hi : tapeBits (viewAt (inputWord x) (M.initCfg x).inputPos.val) =
      delimit [false] ++ inputScan x := by
    rw [inputScan_eq]
    rfl
  simp only [initialBits, configBits, hs, ho, hi, hu, List.ofFn_const, w]

private def acceptsBits (S : Type) [Fintype S] (z : Word) : Bool :=
  same (fieldAt 0 z) (stateBits (none : Option S)) && same (fieldAt 1 z) [true]

private theorem polyAcceptsBits (S : Type) [Fintype S] : IsPolyTime (acceptsBits S) :=
  (polySame (polyFieldAt 0) (polyConst _)).combine Bool.and
    (polySame (polyFieldAt 1) (polyConst _))

private theorem acceptsBits_spec {k : ℕ} {S : Type} [Fintype S] {x : Word} (w : ℕ)
    (c : Cfg k Bool S x) : acceptsBits S (configBits w c) = true ↔
      c.Halted ∧ c.output = [true] := by
  simp [acceptsBits, state_configBits, output_configBits, same_eq, stateBits_injective.eq_iff,
    outputBits]

private def spaceBound (a b n : ℕ) := a * Nat.log 2 (n + 1) + b

private theorem path_fits {k : ℕ} {S : Type} {M : MultiTapeNTM k Bool S} {a b : ℕ} {x : Word}
    (hs : ∀ p : M.ComputationPath x, p.space ≤ spaceBound a b x.length)
    (p : M.ComputationPath x) : WorkFits (width a b x.length) p.last := by
  intro i
  apply (p.storage_fitsIn.pos_le i).trans
  have hb : p.spaceUsedByTape i ≤ p.space := by
    exact Finset.single_le_sum (f := p.spaceUsedByTape) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  exact hb.trans ((hs p).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left a (Nat.log_le_self _ _)) b))

private def extendPath {k : ℕ} {S : Type} {M : MultiTapeNTM k Bool S} {x : Word}
    (p : M.ComputationPath x) (c : Cfg k Bool S x) (h : M.Step p.last c) :
    M.ComputationPath x :=
  ⟨p.toRunPath.snoc c h, by rw [RelSeries.head_snoc]; exact p.head_eq⟩

private theorem configs_of_reachable {k : ℕ} {S : Type} [Fintype S] {M : MultiTapeNTM k Bool S}
    {a b : ℕ} {x v : Word}
    (hs : ∀ p : M.ComputationPath x, p.space ≤ spaceBound a b x.length)
    (hv : Relation.ReflTransGen (edge (rules M)) (initialBits M a b x) v) :
    ∃ p : M.ComputationPath x,
      configBits (width a b x.length) p.last = v ∧ liveOutput p.last.output := by
  induction hv with
  | refl =>
    exact ⟨⟨RelSeries.singleton _ (M.initCfg x), rfl⟩, (initialBits_eq M a b x).symm, Or.inl rfl⟩
  | @tail u v _ hv ih =>
    obtain ⟨p, rfl, hp⟩ := ih
    obtain ⟨r, hr, he, rfl⟩ := hv
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hr
    obtain ⟨hq, ho, hinput, hwork⟩ := (entryMatches_spec (path_fits hs p) e).mp he
    have hstep : M.Step p.last (e.action.apply p.last) := by
      simp only [MultiTapeNTM.Step, hq, hinput, hwork]
      exact ⟨e.action, (mem_table M e).mp he', rfl⟩
    let p' := extendPath p _ hstep
    have hlast : p'.last = e.action.apply p.last := RelSeries.last_snoc _ _ hstep
    refine ⟨p', ?_, ?_⟩
    · rw [hlast]
      exact (entryTarget_spec e (path_fits hs p) (hlast ▸ path_fits hs p') hp ho).symm
    · rw [hlast, Action.apply_output]
      exact (permitsOutput_spec _ _ hp).mp ho

private theorem reachable_of_path {k : ℕ} {S : Type} [Fintype S] {M : MultiTapeNTM k Bool S}
    {a b : ℕ} {x : Word}
    (hs : ∀ p : M.ComputationPath x, p.space ≤ spaceBound a b x.length)
    (p : M.ComputationPath x) (ho : liveOutput p.last.output) :
    Relation.ReflTransGen (edge (rules M)) (initialBits M a b x)
      (configBits (width a b x.length) p.last) := by
  obtain ⟨r, hhead⟩ := p
  change liveOutput r.last.output at ho
  change Relation.ReflTransGen _ _ (configBits _ r.last)
  induction r using RelSeries.inductionOn' with
  | singleton c =>
    change c = M.initCfg x at hhead
    subst c
    rw [RelSeries.last_singleton, ← initialBits_eq M a b x]
  | snoc r c h ih =>
    rw [RelSeries.head_snoc] at hhead
    rw [RelSeries.last_snoc] at ho ⊢
    change M.Step r.last c at h
    cases hq : r.last.state with
    | none =>
      have hc := (MultiTapeNTM.step_of_halt hq).mp h
      subst c
      exact ih hhead ho
    | some q =>
      obtain ⟨a', ha', rfl⟩ : ∃ a', M.Tr q r.last.inputSymbol r.last.workTapeSymbols a' ∧
          c = a'.apply r.last := by simpa [MultiTapeNTM.Step, hq] using h
      have hr : liveOutput r.last.output := by
        rcases ho with ho | ho
        · exact Or.inl (List.append_eq_nil_iff.mp ho).1
        · have hp : r.last.output <+: [true] := ⟨a'.output.toList, ho⟩
          rcases hp with ⟨l, hl⟩
          cases he : r.last.output with
          | nil => exact Or.inl rfl
          | cons bit rest =>
            have hbits : bit = true ∧ rest ++ l = [] := by simpa only [he,
              List.cons_append, List.cons.injEq] using hl
            exact Or.inr (by simp [hbits.1, (List.append_eq_nil_iff.mp hbits.2).1])
      let p₀ : M.ComputationPath x := ⟨r, hhead⟩
      let p₁ := extendPath p₀ _ h
      have hf₁ : WorkFits (width a b x.length) (a'.apply r.last) := by
        simpa [p₁, extendPath] using path_fits hs p₁
      let e : Entry k S := ⟨q, r.last.inputSymbol, r.last.workTapeSymbols, a'⟩
      have he : permitsOutput a'.output (outputBits r.last.output) = true :=
        (permitsOutput_spec _ _ hr).mpr ho
      refine (ih hhead hr).tail ⟨entryRule e, List.mem_map.mpr ⟨e, (mem_table M e).mpr ha', rfl⟩,
        (entryMatches_spec (path_fits hs p₀) e).mpr ⟨hq, he, rfl, rfl⟩, ?_⟩
      exact entryTarget_spec e (path_fits hs p₀) hf₁ hr he

/-! ### Polynomial storage and time bounds -/

open Cslib.Complexity.ConfigurationGraph (Vertex UsesAtMost exists_encard_vertex_le
  usesAtMost_core_last)

private theorem length_frames_le (ws : List Word) (m : ℕ) (hm : ∀ z ∈ ws, z.length ≤ m) :
    (frames ws).length ≤ ws.length * (2 * m + 1) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw := hm w List.mem_cons_self
    have hws := ih (fun z hz => hm z (List.mem_cons_of_mem _ hz))
    rw [frames_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem tapeBits_length (l : List Symbol) (i : ℕ) :
    (tapeBits (viewAt l i)).length ≤ 6 * l.length + 1 := by
  have h (r : List Symbol) : (frames (r.map symbolBits)).length ≤ 3 * r.length := by
    have hl := length_frames_le (r.map symbolBits) 1 (by
      intro z hz
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
      cases b <;> simp [symbolBits])
    simpa [Nat.mul_comm] using hl
  have hleft := h (l.take i).reverse
  have hright := h (l.drop i)
  simp only [tapeBits, viewAt, List.length_append, length_delimit, List.length_reverse,
    List.length_take, List.length_drop] at hleft hright ⊢
  omega

private def fieldBound (S : Type) [Fintype S] (a b : ℕ) : ℕ :=
  Fintype.card (Option S) + 12 * (a + b) + 14

private theorem configBits_length {k : ℕ} {S : Type} [Fintype S] (a b : ℕ)
    {x : Word} (c : Cfg k Bool S x) :
    (configBits (width a b x.length) c).length ≤
      (k + 3) * (2 * (fieldBound S a b * (x.length + 1)) + 1) := by
  unfold configBits
  refine (length_frames_le _ (fieldBound S a b * (x.length + 1)) ?_).trans ?_
  · intro z hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn] at hz
    have hsize : Fintype.card (Option S) ≤ fieldBound S a b * (x.length + 1) := by
      have hcard : Fintype.card (Option S) ≤ fieldBound S a b := by
        unfold fieldBound
        omega
      exact hcard.trans (Nat.le_mul_of_pos_right _ (by omega))
    rcases hz with ((rfl | rfl | rfl) | ⟨i, rfl⟩)
    · rw [stateBits, BinaryNatEncoding.length_bitEncode]
      have h := (Fintype.equivFin (Option S) c.state).isLt.le
      exact ((Nat.size_le.mpr Nat.lt_two_pow_self).trans h).trans hsize
    · simp only [outputBits, List.length_cons, List.length_nil, zero_add]
      exact Nat.le_trans (by simp [fieldBound]) (Nat.le_mul_of_pos_right _ (by omega))
    · apply (tapeBits_length _ _).trans
      rw [length_inputWord]
      simp only [fieldBound, Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega
    · apply (tapeBits_length _ _).trans
      have hw : width a b x.length ≤ (a + b) * (x.length + 1) := by
        rw [width, Nat.add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right b (by omega)) _
      have hc : 12 * (a + b) + 7 ≤ fieldBound S a b := by
        unfold fieldBound
        omega
      apply le_trans _ (Nat.mul_le_mul_right _ hc)
      rw [workWord, List.length_ofFn, Nat.add_mul, Nat.mul_assoc]
      have h₁ := Nat.mul_le_mul_left 12 hw
      have h₂ : 7 ≤ 7 * (x.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  · simp [Nat.add_comm]
    omega

private def graphSpace (a b n : ℕ) : ℕ := (a + 1) * Nat.log 2 (n + 1) + (b + 1)

private theorem graphSpace_clog (a b n : ℕ) : Nat.clog 2 n ≤ graphSpace a b n := by
  have hn : Nat.clog 2 n ≤ Nat.log 2 (n + 1) + 1 :=
    Nat.clog_le_of_le_pow
      ((Nat.le_succ n).trans (Nat.lt_pow_succ_log_self one_lt_two (n + 1)).le)
  unfold graphSpace
  rw [Nat.add_mul, one_mul]
  omega

private theorem graphSpace_one (a b n : ℕ) : 1 ≤ graphSpace a b n := by
  unfold graphSpace
  omega

private noncomputable def snapshot {k : ℕ} {S : Type} [Fintype S] (x : Word) (a b : ℕ)
    (p : Vertex k Bool S x.length (graphSpace a b x.length) × Bool) : Word :=
  let c := p.1.val
  configBits (width a b x.length)
    (⟨c.2.state, c.1, c.2.workTapes, c.2.workTapePos, if p.2 then [true] else []⟩ : Cfg k Bool S x)

private theorem snapshot_of_reachable {k : ℕ} {S : Type} [Fintype S] {M : MultiTapeNTM k Bool S}
    {a b : ℕ} {x v : Word}
    (hs : ∀ p : M.ComputationPath x, p.space ≤ spaceBound a b x.length)
    (hv : Relation.ReflTransGen (edge (rules M)) (initialBits M a b x) v) :
    ∃ p, snapshot x a b (S := S) (k := k) p = v := by
  obtain ⟨r, rfl, ho⟩ := configs_of_reachable hs hv
  have h : r.space ≤ graphSpace a b x.length := by
    apply (hs r).trans
    simp [spaceBound, graphSpace, Nat.add_mul]
    omega
  let c : Vertex k Bool S x.length (graphSpace a b x.length) :=
    ⟨r.last.core, (usesAtMost_core_last r).mono h⟩
  refine ⟨(c, decide (r.last.output = [true])), ?_⟩
  have he : (if decide (r.last.output = [true]) then [true] else []) = r.last.output := by
    rcases ho with h | h <;> simp [h]
  simp only [snapshot, c, Cfg.core, Cfg.storage]
  rw [he]

private def countBound (a b C n : ℕ) : ℕ :=
  (2 * 2 ^ (C * (b + 1))) * (n + 1) ^ (C * (a + 1))

private theorem pow_graphSpace_le (a b C n : ℕ) :
    2 * 2 ^ (C * graphSpace a b n) ≤ countBound a b C n := by
  let d := C * (a + 1)
  have h := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)) d
  have hpow : 2 ^ (d * Nat.log 2 (n + 1)) ≤ (n + 1) ^ d := by
    simpa only [← pow_mul, Nat.mul_comm d] using h
  have he : C * graphSpace a b n = d * Nat.log 2 (n + 1) + C * (b + 1) := by
    rw [graphSpace, Nat.mul_add, ← Nat.mul_assoc]
  rw [countBound, he, pow_add, mul_comm (2 ^ (d * Nat.log 2 (n + 1))), ← mul_assoc]
  exact Nat.mul_le_mul_left _ hpow

private theorem reached_list_bound {k : ℕ} {S : Type} [Fintype S] {M : MultiTapeNTM k Bool S}
    {a b C : ℕ} {x : Word}
    (hc : ∀ n s, Nat.clog 2 n ≤ s →
      ENat.card (Vertex k Bool S n s) ≤ 2 ^ (C * max s 1))
    (hs : ∀ p : M.ComputationPath x, p.space ≤ spaceBound a b x.length)
    {vs : List Word} (hn : vs.Nodup)
    (hr : ∀ v ∈ vs, Relation.ReflTransGen (edge (rules M)) (initialBits M a b x) v) :
    vs.length ≤ countBound a b C x.length := by
  classical
  let V := Vertex k Bool S x.length (graphSpace a b x.length)
  have hV : ENat.card V ≤ ((2 ^ (C * graphSpace a b x.length) : ℕ) : ℕ∞) := by
    simpa only [V, max_eq_left (graphSpace_one a b x.length), Nat.cast_pow, Nat.cast_ofNat] using
      hc _ _ (graphSpace_clog a b x.length)
  have : Finite V := ENat.card_lt_top.mp (hV.trans_lt (ENat.natCast_lt_top _))
  let := Fintype.ofFinite V
  have hb : Fintype.card V ≤ 2 ^ (C * graphSpace a b x.length) := by
    rwa [ENat.card_eq_coe_fintype_card, ENat.natCast_le_natCast] at hV
  let pool : Finset Word := Finset.univ.image (snapshot x a b (S := S) (k := k))
  have hsub : vs.toFinset ⊆ pool := by
    intro v hv
    obtain ⟨p, hp⟩ := snapshot_of_reachable hs (hr v (List.mem_toFinset.mp hv))
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩
  calc
    vs.length = vs.toFinset.card := (List.toFinset_card_of_nodup hn).symm
    _ ≤ pool.card := Finset.card_le_card hsub
    _ ≤ Fintype.card (V × Bool) := by simpa only [pool, Finset.card_univ] using
      (Finset.card_image_le (s := (Finset.univ : Finset (V × Bool)))
        (f := snapshot x a b (S := S) (k := k)))
    _ ≤ 2 * 2 ^ (C * graphSpace a b x.length) := by
      rw [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm (Fintype.card V)]
      exact Nat.mul_le_mul_left 2 hb
    _ ≤ countBound a b C x.length := pow_graphSpace_le a b C x.length

private def fieldPoly (S : Type) [Fintype S] (k a b : ℕ) : Polynomial ℕ :=
  open Polynomial in C (k + 3) * (2 * (C (fieldBound S a b) * (X + 1)) + 1)

private def countPoly (a b C₀ : ℕ) : Polynomial ℕ :=
  open Polynomial in C (2 * 2 ^ (C₀ * (b + 1))) * (X + 1) ^ (C₀ * (a + 1))

private def searchBudget (S : Type) [Fintype S] (k a b C : ℕ) : Polynomial ℕ :=
  6 * countPoly a b C * (2 * fieldPoly S k a b + 1) + 3

private theorem searchBudget_eval {S : Type} [Fintype S] (k a b C n : ℕ) :
    (searchBudget S k a b C).eval n = 6 * countBound a b C n *
      (2 * ((k + 3) * (2 * (fieldBound S a b * (n + 1)) + 1)) + 1) + 3 := by
  simp [searchBudget, fieldPoly, countPoly, countBound]

private theorem simulation {k : ℕ} {S : Type} [Finite S] (M : MultiTapeNTM k Bool S)
    (L : DecisionProblem) (a b : ℕ)
    (hs : ∀ x, ∀ p : M.ComputationPath x, p.space ≤ spaceBound a b x.length)
    (hL : NTMDecides M (langOf L)) : IsPolyTime L := by
  let := Fintype.ofFinite S
  obtain ⟨C, hC⟩ := exists_encard_vertex_le k Bool S
  refine polyReachability (rules M) (polyRules M) (initialBits M a b) (polyInitialBits M a b)
    (acceptsBits S) (polyAcceptsBits S) (searchBudget S k a b C) ?_ ?_ L ?_
  · intro x i
    have h := searchInvariant_iterate (rules M) (initialBits M a b x) i
    have hb := reached_list_bound hC (hs x) h.1.1 h.2.2.1
    rw [searchBudget_eval]
    calc
      _ ≤ countBound a b C x.length := hb
      _ ≤ _ := by
        rw [Nat.mul_comm 6, Nat.mul_assoc]
        exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_add_right _ _)
  · intro x i
    let s := (searchStep (rules M))^[i] (startSearch (initialBits M a b x))
    obtain ⟨⟨hn, ht, hsub⟩, _, hr, _⟩ := searchInvariant_iterate (rules M)
      (initialBits M a b x) i
    have h₁ := reached_list_bound hC (hs x) hn hr
    have h₂ := reached_list_bound hC (hs x) ht (fun v hv => hr v (hsub hv))
    let m := (k + 3) * (2 * (fieldBound S a b * (x.length + 1)) + 1)
    have hlen (v : Word) (hv : v ∈ s.1) : v.length ≤ m := by
      obtain ⟨p, rfl, _⟩ := configs_of_reachable (hs x) (hr v hv)
      exact configBits_length a b p.last
    have hl₁ := (length_frames_le s.1 m hlen).trans (Nat.mul_le_mul_right _ h₁)
    have hl₂ := (length_frames_le s.2 m (fun v hv => hlen v (hsub hv))).trans
      (Nat.mul_le_mul_right _ h₂)
    change (delimit (encodeSearch s)).length ≤ _
    rw [searchBudget_eval]
    change _ ≤ 6 * countBound a b C x.length * (2 * m + 1) + 3
    simp only [encodeSearch, length_delimit, List.length_append]
    rw [Nat.mul_assoc]
    omega
  · intro x
    change x ∈ langOf L ↔ _
    rw [hL x]
    constructor
    · rintro ⟨p, hp, ho⟩
      exact ⟨_, reachable_of_path (hs x) p (Or.inr ho), (acceptsBits_spec _ _).mpr ⟨hp, ho⟩⟩
    · rintro ⟨v, hv, ha⟩
      obtain ⟨p, rfl, _⟩ := configs_of_reachable (hs x) hv
      exact ⟨p, (acceptsBits_spec _ _).mp ha⟩

/-- **NL is contained in P.** Every decision problem in NL, the class of nondeterministic
logarithmic space, also belongs to P, the class of decision problems computable in deterministic
polynomial time.

Source: S. Arora and B. Barak, Computational Complexity: A
Modern Approach, 2009, Theorem 4.14 (NL ⊆ P); C. H. Papadimitriou, Computational
Complexity, 1994. -/
public theorem nl_subset_p :
    NL ⊆ MetaMathlibExt.ComplexityTheory.P := by
  intro L hL
  obtain ⟨c, c₁, c₂, k, S, hS, M, hs, hd⟩ := hL
  apply simulation M L (c₁ * c) (c₁ * c + c₂) _ hd
  intro x p
  simpa [spaceBound, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using hs x p

end

end MetaMathlibExt.Complexity.KeyTheorems.NLSubsetP
