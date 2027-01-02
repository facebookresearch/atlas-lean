/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Chart

/-!
# Joining the six-track passages

A run through one square enters at a boundary point, goes through
one vertex, and exits at a boundary point. Reverse passages reverse
the track order as well as the direction of each track. Only one of
two neighboring squares counts their shared joint.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes

open Tiles Wires

/-- One passage in a specified direction through a placed template. -/
structure Run where
  pose : Pose
  part : Pass
  rev : Bool
  deriving DecidableEq

/-- Source arm, directed passages in order, and receiving disk arm. -/
structure Cable where
  start : Pose
  src : Source
  runs : List Run
  stop : Pose
  dst : Sink
  deriving DecidableEq

variable {v : Z} {s t : Socket} {l : List Run} {r : Run} {m : Multiset Stamp}

namespace Run

/-- Share traversed by this passage. -/
def stamp (r : Run) : Stamp := ⟨r.pose, .pass r.part⟩

/-- Entry socket. -/
def input (r : Run) : Socket := ⟨r.pose, if r.rev then r.part.left else r.part.right⟩

/-- Exit socket. -/
def output (r : Run) : Socket := ⟨r.pose, if r.rev then r.part.right else r.part.left⟩

/-- The middle point on the track. -/
def via (r : Run) (v : Z) (i : Fin 6) :=
  r.pose.put v (r.part.via (if r.rev then i.rev else i))

private theorem rev_pitch (i : Fin 6) : pitch i.rev = -pitch i := by
  revert i
  decide +kernel

/-- If the chart contains the passage share, both consecutive steps
of each track are segments in the chart. -/
theorem connects (h : r.stamp ∈ m) (v : Z) (i : Fin 6) :
    Ink m v (r.pose.put v (r.input.mouth.take i)) (r.via v i) ∧
    Ink m v (r.via v i) (r.pose.put v (r.output.mouth.send i)) := by
  rcases r with ⟨p, a, _ | _⟩
  · exact ⟨Stamp.draw h (a.test i).1, Stamp.draw h (a.test i).2⟩
  · have he := (Stamp.draw (v := v) h (a.test i.rev).2).symm
    have hf := (Stamp.draw (v := v) h (a.test i.rev).1).symm
    simp only [Mouth.send, Mouth.take, rev_pitch, sub_neg_eq_add, ← sub_eq_add_neg] at he hf
    exact ⟨he, hf⟩

end Run

/-- The run list matches at both ends and between successive passages. -/
def Fits (s : Socket) (t : Socket) : List Run → Prop
  | [] => Meets s t
  | a :: l => Meets s a.input ∧ Fits a.output t l

/-- Decide whether a list of runs connects sockets `s` and `t` by checking that consecutive
sockets meet, including both ends. For the empty list, check `Meets s t`. -/
instance instDecidableFits (s t : Socket) (l : List Run) : Decidable (Fits s t l) := by
  induction l generalizing s with
  | nil => rw [Fits]; infer_instance
  | cons a l ih =>
    rw [Fits]
    let := ih a.output
    infer_instance

/-- A track from an output joint up to and including its destination
joint but excluding any extra points needed at a pin. -/
def trail (v : Z) (i : Fin 6) (s : Socket) : List Run → List Z
  | [] => [s.pose.put v (s.mouth.send i)]
  | a :: l => s.pose.put v (s.mouth.send i) :: a.via v i :: trail v i a.output l

/-- For fitting runs whose stamps belong to the chart, the trail is
a chain in the chart ending at the receiving socket. -/
theorem Fits.chain (h : Fits s t l) (hm : ∀ a ∈ l, Run.stamp a ∈ m)
    (v : Z) (i : Fin 6) :
    (trail v i s l).IsChain (Ink m v) ∧
      ∃ w, trail v i s l = w ++ [t.pose.put v (t.mouth.take i)] := by
  induction l generalizing s with
  | nil => exact ⟨.singleton _, [], congrArg (fun x => [x]) ((show Meets s t from h).joint v i).1⟩
  | cons a l ih =>
    obtain ⟨h₁, h₂⟩ := (show Meets s a.input ∧ Fits a.output t l from h)
    obtain ⟨hc, w, hw⟩ := ih h₂ (fun z hz => hm z (List.mem_cons_of_mem _ hz))
    obtain ⟨hp, hq⟩ := Run.connects (hm a List.mem_cons_self) v i
    rw [trail, (h₁.joint v i).1]
    refine ⟨List.IsChain.cons_cons hp ?_, a.pose.put v (a.input.mouth.take i) ::
      a.via v i :: w, congrArg
      (fun z => a.pose.put v (a.input.mouth.take i) :: a.via v i :: z) hw⟩
    cases l <;> exact .cons_cons hq hc

namespace Cable

/-- The socket sending the tracks. -/
def fromArm (c : Cable) : Socket := ⟨c.start, c.src.mouth⟩

/-- The socket receiving the tracks. -/
def toArm (c : Cable) : Socket := ⟨c.stop, c.dst.mouth⟩

/-- All shares used, in order from source to disk. -/
def stamps (c : Cable) : List Stamp :=
  ⟨c.start, .first c.src⟩ :: (c.runs.map Run.stamp ++ [⟨c.stop, .last c.dst⟩])

/-- All six tracks, extended at pin disks by the extra lead vertices. -/
def track (c : Cable) (v : Z) (i : Fin 6) :=
  trail v i c.fromArm c.runs ++ (c.dst.extra i).map (c.stop.put v)

/-- Origin-to-disk track description for every arm. -/
def bundles {E : Type} (v : Z) (c : E → Cable) : Bundles E where
  sw e i := (c e).start.put v ((c e).src.sw i)
  join e i := (c e).stop.put v ((c e).dst.join i)
  rail e := (c e).track v
  aroundSwitch e := (c e).src.around.map ((c e).start.put v)
  aroundDisk e := (c e).dst.around.map ((c e).stop.put v)

/-- Each cable track is nonempty. -/
theorem nonempty (c : Cable) (v : Z) (i : Fin 6) : c.track v i ≠ [] := by
  unfold track
  cases c.runs <;> simp [trail]

end Cable

private def pack (p : Pose) (v : Z) (l : List Z) : Multiset Z :=
  ↑((l.filter p.keeps).map (p.put v))

private theorem pack_add (p : Pose) (v : Z) (a b : List Z) :
    pack p v (a ++ b) = pack p v a + pack p v b := by
  simp only [pack, List.filter_append, List.map_append, Multiset.coe_add]

private theorem pack_six (p : Pose) (v : Z) (f : Fin 6 → List Z) :
    pack p v (six f) = ∑ i, pack p v (f i) := by
  simp [six, pack_add, Fin.sum_univ_succ]

private theorem pack_inside (p : Pose) (v : Z) (a : Share)
    {l : List Z} (h : l ⊆ a.core) : pack p v l = ↑(l.map (p.put v)) := by
  have hk : l.filter p.keeps = l := by
    apply List.filter_eq_self.mpr
    intro x hx
    have ht := (Share.bounds a.shape).2.2 x (List.mem_flatMap.mpr ⟨a, a.mem, h hx⟩)
    simp only [abs_lt] at ht
    cases hp : p.spin <;> simp [Pose.keeps, hp, rot] <;> omega
  unfold pack
  rw [hk]

private def emits (v : Z) (s : Socket) (i : Fin 6) :=
  pack s.pose v [s.mouth.send i]

private def takes (v : Z) (s : Socket) (i : Fin 6) :=
  pack s.pose v [s.mouth.take i]

private theorem joint_pack (h : Meets s t) (hs : |s.mouth.offset| ≤ 5000)
    (v : Z) (i : Fin 6) :
    ({s.pose.put v (s.mouth.send i)} : Multiset Z) = emits v s i + takes v t i := by
  have ht : |t.mouth.offset| ≤ 5000 := by rw [h.2.2, abs_neg]; exact hs
  obtain ⟨he, ho⟩ := h.joint v i
  simp only [emits, takes, pack, List.filter_cons, s.out_iff hs, t.in_iff ht, ho]
  cases s.owns <;> simp [he]

private theorem pass_bound (a : Pass) : |a.offset| ≤ 5000 := by
  cases a with
  | straight | bend => decide
  | across h | elbow h => cases h <;> decide

private theorem out_bound (a : Run) : |a.output.mouth.offset| ≤ 5000 := by
  unfold Run.output
  split <;> simpa [Pass.right, Pass.left] using pass_bound a.part

private def shareRun (v : Z) (a : Run) (i : Fin 6) : Multiset Z :=
  takes v a.input i + {a.via v i} + emits v a.output i

private theorem trail_stock (h : Fits s t l) (hs : |s.mouth.offset| ≤ 5000)
    (v : Z) (i : Fin 6) :
    (↑(trail v i s l) : Multiset Z) =
      emits v s i + (l.map fun a => shareRun v a i).sum + takes v t i := by
  induction l generalizing s with
  | nil =>
    rw [List.map_nil, List.sum_nil, add_zero]
    exact joint_pack h hs v i
  | cons a l ih =>
    obtain ⟨h₁, h₂⟩ := (show Meets s a.input ∧ Fits a.output t l from h)
    change ({s.pose.put v (s.mouth.send i)} : Multiset Z) +
      ({a.via v i} + ↑(trail v i a.output l)) = _
    rw [joint_pack h₁ hs, ih h₂ (out_bound a), List.map_cons, List.sum_cons]
    dsimp only [shareRun]
    ac_rfl

private theorem in_six (f : Fin 6 → List Z) (i : Fin 6) : f i ⊆ six f := by
  intro z hz
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by clear hz; revert i; decide
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [six, hz]

private theorem pass_stock (a : Run) (v : Z) :
    Stamp.stock v a.stamp = ∑ i, shareRun v a i := by
  rcases a with ⟨p, g, rev⟩
  let f := fun i : Fin 6 => [g.right.take i, g.via i, g.left.send i]
  change pack p v (six f) = _
  rw [pack_six]
  have h (i : Fin 6) : pack p v (f i) =
      pack p v [g.right.take i] + {p.put v (g.via i)} + pack p v [g.left.send i] := by
    have hu : [g.via i] ⊆ (Share.pass g).core := in_six (fun j => [g.via j]) i
    rw [← Multiset.coe_singleton, ← List.map_singleton (f := p.put v),
      ← pack_inside p v _ hu, ← pack_add, ← pack_add]
    rfl
  cases rev
  · exact Finset.sum_congr rfl fun i _ => h i
  · rw [← Equiv.sum_comp (Equiv.ofBijective Fin.rev Fin.revPerm.bijective)
      (fun i : Fin 6 => pack p v (f i))]
    refine Finset.sum_congr rfl ?_
    intro i _
    change pack p v (f i.rev) = _
    rw [h]
    simp [shareRun, takes, emits, Run.input, Run.output, Run.via, Mouth.take, Mouth.send,
      Run.rev_pitch, sub_eq_add_neg]
    ac_rfl

private theorem steps_stock (l : List Run) (v : Z) :
    (↑(l.map Run.stamp) : Multiset Stamp).bind (Stamp.stock v) =
      ∑ i, (l.map fun a => shareRun v a i).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, ← Multiset.cons_coe, Multiset.cons_bind, ih, pass_stock]
    simp [Finset.sum_add_distrib]

private theorem first_stock (a : Source) (p : Pose) (v : Z) :
    Stamp.stock v ⟨p, .first a⟩ =
      ↑((quartet a.sw).map (p.put v)) + ↑(a.around.map (p.put v)) +
        ∑ i, emits v ⟨p, a.mouth⟩ i := by
  change pack p v (quartet a.sw ++ a.around ++ six fun i => [a.mouth.send i]) = _
  have ha : quartet a.sw ++ a.around ⊆ (Share.first a).core := List.Subset.refl _
  rw [pack_add, pack_inside p v _ ha, pack_six,
    List.map_append, ← Multiset.coe_add]
  rfl

private theorem last_stock (a : Sink) (p : Pose) (v : Z) :
    Stamp.stock v ⟨p, .last a⟩ =
      ↑((quartet a.join).map (p.put v)) + ↑(a.around.map (p.put v)) +
        ∑ i, (takes v ⟨p, a.mouth⟩ i + (↑((a.extra i).map (p.put v)) : Multiset Z)) := by
  change pack p v (quartet a.join ++ a.around ++ six a.lead) = _
  have ha : quartet a.join ++ a.around ⊆ (Share.last a).core :=
    fun _ h => List.mem_append_left _ h
  rw [pack_add, pack_inside p v _ ha, pack_six, List.map_append, ← Multiset.coe_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : a.extra i ⊆ (Share.last a).core :=
    fun _ h => List.mem_append_right _ (in_six a.extra i h)
  rw [← pack_inside p v _ hi]
  exact pack_add p v [a.mouth.take i] (a.extra i)

private theorem src_bound (a : Source) : |a.mouth.offset| ≤ 5000 := by
  cases a with
  | four i | five i => revert i; decide +kernel

/-- For a cable with fitting runs the coordinates contributed are
exactly the stocks of its shares, counting each joint on one side. -/
theorem Cable.supply {E : Type} (c : E → Cable) (e : E) (v : Z)
    (h : Fits (c e).fromArm (c e).toArm (c e).runs) :
    (bundles v c).supply e = (↑(c e).stamps : Multiset Stamp).bind (Stamp.stock v) := by
  have ht (i : Fin 6) : (↑((c e).track v i) : Multiset Z) =
      emits v (c e).fromArm i + ((c e).runs.map fun a => shareRun v a i).sum +
        takes v (c e).toArm i + ↑(((c e).dst.extra i).map ((c e).stop.put v)) := by
    rw [track, ← Multiset.coe_add, trail_stock h (src_bound _)]
  rw [stamps, ← Multiset.cons_coe, Multiset.cons_bind, ← Multiset.coe_add, Multiset.add_bind,
    Multiset.coe_singleton, Multiset.singleton_bind, first_stock, last_stock, steps_stock]
  simp only [Bundles.supply, bundles, ht, Finset.sum_add_distrib, Bundles.sector, Bundles.quad,
    quartet, List.map_cons, List.map_nil, fromArm, toArm]
  ac_rfl

open Switch

variable {E : Type} [Fintype E]

/-- The multiset of shares used by a finite family of cables. -/
def chart (c : E → Cable) : Multiset Stamp := ∑ e, (↑(c e).stamps : Multiset Stamp)

/-- The chart has compatible shares and the chosen tracks fit. At
each end, the indicated permutation advances to the next sector at
the same pose. All private disks use the rotation from leaf to incoming. -/
structure Weave (g : Diagram E) (c : E → Cable) : Prop where
  ok : Compatible (chart c)
  fit : ∀ e, Fits (c e).fromArm (c e).toArm (c e).runs
  front : ∀ e, (c (g.s e)).start = (c e).start ∧ (c (g.s e)).src = (c e).src.succ
  rear : ∀ e, (c (g.t e)).stop = (c e).stop ∧ (c (g.t e)).dst = (c e).dst.succ
  privateDisk : ∀ e, g.rev e = true

variable {g : Diagram E} {c : E → Cable}

omit [Fintype E] in
private theorem bind_sum (s : Finset E) (v : Z) :
    (∑ e ∈ s, (↑(c e).stamps : Multiset Stamp)).bind (Stamp.stock v) =
      ∑ e ∈ s, (↑(c e).stamps : Multiset Stamp).bind (Stamp.stock v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.add_bind, ih]

/-- In a finite weave, all path vertices have distinct coordinates at every translation. -/
theorem Weave.distinct (h : Weave g c) (v : Z) :
    Function.Injective ((Cable.bundles v c).paths g).atVertex := by
  apply Bundles.distinct
  have hn := h.ok.nodup v
  rw [chart, bind_sum] at hn
  simpa only [fun e => Cable.supply c e v (h.fit e)] using hn

/-- The chart of a finite cable family contains every share of each cable in the family. -/
theorem mem_chart (c : E → Cable) (e : E) {a : Stamp} (ha : a ∈ (c e).stamps) : a ∈ chart c :=
  Multiset.mem_sum.mpr ⟨e, Finset.mem_univ _, Multiset.mem_coe.mpr ha⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes
