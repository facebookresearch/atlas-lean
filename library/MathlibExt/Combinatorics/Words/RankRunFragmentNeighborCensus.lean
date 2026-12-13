/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Fragment-end coincidences in a ranked insertion record -/

@[expose] public section
namespace RankFragments
open Finset

/-- **A rank joins an optional left and right fragment into a single new word.**
The current fragments form a finite set of nonempty words on earlier ranks.
The two selected fragments are ordered and must be distinct when both are
present. An empty word signifies a missing side. With a new rank n the
selected fragments disappear and their concatenation with n between them
becomes one fragment. Unselected fragments keep their internal order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The ranked fragment update is local. Defined here. -/
def grow (n : ℕ) (F : Finset (List ℕ)) (l r : List ℕ) : Finset (List ℕ) :=
  insert (l++n::r) ((F.erase l).erase r)

/-- **A record specifies separately whether each side joins an older run.**
An allowed set of left choices may contain the empty sentinel. If the new
rank has a right neighbor from an older run, the chosen right word must be
present and different from the left choice. Otherwise the right choice is
empty. This rule also covers a birth with neither side previously exposed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word positions. The directional record menu is local. Defined here. -/
def menu (F T : Finset (List ℕ)) (right : Bool) :=
  T.biUnion (fun l => (if right then F.erase l else {[]}).image (Prod.mk l))

private theorem pairmem (F T : Finset (List ℕ)) (b : Bool) (l r : List ℕ) :
    (l,r) ∈ menu F T b ↔ l ∈ T ∧ r ∈ (if b then F.erase l else {[]}) := by
  simp [menu]

/-- **The updated forest and the fresh rank identify the earlier forest and both joined words.**
Every old fragment must be nonempty and contain only ranks below the fresh
one. Each selected nonempty side must belong to its own old forest. Two
such updates at the same rank give equal sets of new fragments exactly when
the two old forests, their left choices and their right choices agree. The
assertion permits empty side choices and singleton old fragments.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered word positions. The unique fragment decoding is local. Proved here. -/
theorem decode (n : ℕ) (F G : Finset (List ℕ)) (l r u v : List ℕ)
    (cf : ∀ w ∈ F, w ≠ [] ∧ ∀ x ∈ w, x < n) (cg : ∀ w ∈ G, w ≠ [] ∧ ∀ x ∈ w, x < n)
    (lf : l = [] ∨ l ∈ F) (rf : r = [] ∨ r ∈ F) (ug : u = [] ∨ u ∈ G) (vg : v = [] ∨ v ∈ G) :
    grow n F l r = grow n G u v ↔ F=G ∧ l=u ∧ r=v := by
  constructor
  · intro eq; have m : l++n::r ∈ grow n G u v := eq ▸ mem_insert_self ..
    have joined : l++n::r=u++n::v := by
      rcases mem_insert.mp m with h|h; · exact h
      have old:=(cg _ (mem_of_mem_erase (mem_of_mem_erase h))).2 n (by simp)
      omega
    have below (L : List ℕ) (old : L=[] ∨ L ∈ F) : ∀ x ∈ L,decide (x<n)=true := by
      rcases old with rfl|h; · simp
      exact fun x xm => decide_eq_true ((cf _ h).2 _ xm)
    have bu : ∀ x ∈ u,decide (x<n)=true := by
      rcases ug with h|h; · simp [h]
      exact fun x xm => decide_eq_true ((cg _ h).2 _ xm)
    have e:=congrArg (List.takeWhile (fun x => decide (x<n))) joined
    rw [List.takeWhile_append_of_pos (below l lf),List.takeWhile_append_of_pos bu] at e
    have lu : l=u := by simpa using e
    subst u; have rv : r=v := by simpa using joined
    subst v; refine ⟨?_,rfl,rfl⟩; ext w; constructor
    · intro wm; by_cases a : w=l
      · subst w; exact ug.resolve_left (cf _ wm).1
      by_cases b : w=r; · subst w; exact vg.resolve_left (cf _ wm).1
      have z : w ∈ grow n F l r := mem_insert_of_mem (mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,wm⟩⟩)
      rw [eq] at z; rcases mem_insert.mp z with h|h
      · subst w; have no:=(cf _ wm).2 n (by simp); omega
      · exact mem_of_mem_erase (mem_of_mem_erase h)
    · intro wm; by_cases a : w=l
      · subst w; exact lf.resolve_left (cg _ wm).1
      by_cases b : w=r; · subst w; exact rf.resolve_left (cg _ wm).1
      have z : w ∈ grow n G l r := mem_insert_of_mem (mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,wm⟩⟩)
      rw [←eq] at z; rcases mem_insert.mp z with h|h
      · subst w; have no:=(cg _ wm).2 n (by simp); omega
      · exact mem_of_mem_erase (mem_of_mem_erase h)
  · rintro ⟨rfl,rfl,rfl⟩; rfl

/-- **The eligible left fragments and distinct right slots give the exact ordered-join count.**
A finite forest has no empty fragment. If the left side is required, its
allowed set is any subset of that forest; otherwise every allowed left
choice is the empty sentinel. A required right side has its own distinct
fragment. The number of choices is the allowed left count times the number
of fragments less one for an occupied left side when a right side is needed,
or just the allowed left count when there is no right side.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies adjacent positions. The ordered-join count is local. Proved here. -/
theorem choices (F T : Finset (List ℕ)) (left right : Bool) (clean : [] ∉ F)
    (ok : ∀ l ∈ T, if left then l ∈ F else l = []) :
    (menu F T right).card=T.card*(if right then F.card-(if left then 1 else 0) else 1) := by
  classical
  rw [menu,card_biUnion]; swap
  · intro i _ j _ ne; apply disjoint_left.mpr; intro x hi hj
    obtain ⟨a,_,rfl⟩:=mem_image.mp hi; obtain ⟨b,_,eq⟩:=mem_image.mp hj
    exact ne (Prod.mk.inj eq).1.symm
  apply sum_const_nat; intro l lm
  rw [card_image_of_injective _ (by intro a b eq; exact (Prod.mk.inj eq).2)]
  have k:=ok l lm; cases right <;> cases left <;> simp_all [card_erase_of_mem]

/-- **One occupied right end can be excluded, required or left unrestricted at the next insertion.**
In a finite forest of r nonempty distinct fragments, precisely one ends in
the named earlier rank u. With a required left side, allowing only that
fragment, every fragment except it, or every fragment gives respectively
one, r minus one, or r left choices. In each case there are r minus one
right choices when the right side is present and one when it is absent.
The three menu sizes are the respective products of these counts.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word adjacency. The named right-end counts are local. Proved here. -/
theorem marked (F : Finset (List ℕ)) (u : ℕ) (right : Bool) (clean : [] ∉ F)
    (one : ∃! w, w ∈ F ∧ w.getLast? = some u) :
    let hit:=F.filter (fun w => w.getLast?=some u)
    let other:=F\hit
    let m:=if right then F.card-1 else 1
    (menu F hit right).card=m ∧ (menu F other right).card=(F.card-1)*m ∧
      (menu F F right).card=F.card*m := by
  classical
  intro hit other m
  obtain ⟨w,hw,unique⟩:=one
  have e : hit={w} := by
    ext x; rw [mem_filter,mem_singleton]; exact ⟨fun h => unique x h,fun h => h ▸ hw⟩
  have count (S : Finset (List ℕ)) (ss : S⊆F) := choices F S true right clean (fun _ h => ss h)
  have sub : hit⊆F := filter_subset ..
  have co : other.card=F.card-hit.card := card_sdiff_of_subset sub
  rw [count hit sub,count other sdiff_subset,count F Subset.rfl,co,e]; simp [m]

private abbrev Forest := Finset (List ℕ)
private abbrev Flag := Bool × Bool
private def opts (F : Forest) (b : Flag) := menu F (if b.1 then F else {[]}) b.2
private def stepF (n : ℕ) (F : Forest) (b : Flag) :=
  (opts F b).image (fun p => grow n F p.1 p.2)
private def clean (n : ℕ) (F : Forest) := ∀ w ∈ F,w≠[] ∧ ∀ x ∈ w,x<n

private theorem valid {F : Forest} {b : Flag} {p : List ℕ × List ℕ} (m : p ∈ opts F b) :
    (p.1=[] ∨ p.1 ∈ F) ∧ (p.2=[] ∨ p.2 ∈ F) := by
  rcases p with ⟨l,r⟩; obtain ⟨lm,rm⟩:=(pairmem ..).mp m
  constructor
  · cases e : b.1 <;> simp_all
  · cases e : b.2 <;> simp_all

private theorem nodeClean {n : ℕ} {F : Forest} (old : clean n F) {b : Flag} {G : Forest}
    (m : G ∈ stepF n F b) : clean (n+1) G := by
  obtain ⟨⟨l,r⟩,pm,rfl⟩:=mem_image.mp m; obtain ⟨lf,rf⟩:=valid pm
  have all (s : List ℕ) (sm : s=[] ∨ s ∈ F) (i : ℕ) (im : i ∈ s) : i<n := by
    rcases sm with rfl|h; · contradiction
    exact (old _ h).2 _ im
  intro w wm; rcases mem_insert.mp wm with e|h
  · subst w; refine ⟨by simp,?_⟩; intro i im; rcases List.mem_append.mp im with h|h
    · exact Nat.lt_succ_of_lt (all l lf i h)
    · rcases List.mem_cons.mp h with rfl|h; · omega
      exact Nat.lt_succ_of_lt (all r rf i h)
  · obtain ⟨nn,lt⟩:=old _ (mem_of_mem_erase (mem_of_mem_erase h))
    exact ⟨nn,fun i m => Nat.lt_succ_of_lt (lt i m)⟩

/-- **The reachable forests for a directional record retain the actual ordered words.**
Ranks start at zero. Store the most recent directional flag first. Its first
bit specifies whether the fresh rank has an exposed fragment immediately to
its left; the second bit does the same on the right. Start with the empty
forest. A complete output is a reachable forest with exactly one fragment.
A forest with several fragments still has unfilled gaps and is not itself a
completed word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The forest observations are local. Defined here. -/
def forests : List (Bool × Bool) → Finset (Finset (List ℕ))
  | [] => {∅}
  | b::h => (forests h).biUnion (fun F =>
      (menu F (if b.1 then F else {[]}) b.2).image (fun p => grow h.length F p.1 p.2))

private theorem fresh {h : List Flag} {F : Forest} (m : F ∈ forests h) : clean h.length F := by
  induction h generalizing F with
  | nil => have e : F=∅ := mem_singleton.mp m; simp [clean,e]
  | cons b h ih => obtain ⟨G,gm,way⟩:=mem_biUnion.mp m; exact nodeClean (ih gm) way

/-- **The terminal register assigns a natural score to a directional rank record.**
A natural weight is given to each possible final forest. The newest flag
comes first in the finite record; the weight at an empty record is the
weight of the empty forest. At a nonempty record the predecessor weight is
the sum of final weights over its permitted ordered joins. Zero weights may
exclude unfinished forests or unwanted adjacencies. The register counts
weights with their ordinary integer multiplicities.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite words. The directional count register is local. Defined here. -/
def score : List (Bool × Bool) → (Finset (List ℕ) → ℕ) → ℕ
  | [],pay => pay ∅
  | b::h,pay => score h (fun F => ∑ p ∈ menu F (if b.1 then F else {[]}) b.2,
      pay (grow h.length F p.1 p.2))

/-- **The score counts each distinct reachable forest once at its specified weight.**
For any finite directional record and any natural weight on final forests,
the score equals the sum of that weight over the actual set of reachable
forests. This applies to impossible records and gives zero for them. In
particular a unit payoff on completed words counts words, not slot names or
traces that yield the same word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named word positions. The exact weighted forest count is local. Proved here. -/
theorem census (h : List (Bool × Bool)) (pay : Finset (List ℕ) → ℕ) :
    score h pay=∑ F ∈ forests h,pay F := by
  classical
  induction h generalizing pay with
  | nil => simp [score,forests]
  | cons b h ih =>
    let next:=fun F (p : List ℕ × List ℕ) => grow h.length F p.1 p.2
    have unique {F G : Forest} (fm : F ∈ forests h) (gm : G ∈ forests h) {p q : List ℕ × List ℕ}
        (pm : p ∈ opts F b) (qm : q ∈ opts G b) (eq : next F p=next G q) : F=G ∧ p=q := by
      obtain ⟨lf,rf⟩:=valid pm; obtain ⟨lg,rg⟩:=valid qm
      obtain ⟨fg,lp,rp⟩:=(decode _ _ _ _ _ _ _ (fresh fm) (fresh gm) lf rf lg rg).mp eq
      exact ⟨fg,Prod.ext lp rp⟩
    rw [score,ih,forests,sum_biUnion]; swap
    · intro F fm G gm ne; apply disjoint_left.mpr; intro x xf xg
      obtain ⟨p,pm,rfl⟩:=mem_image.mp xf; obtain ⟨q,qm,eq⟩:=mem_image.mp xg
      exact ne (unique fm gm pm qm eq.symm).1
    apply sum_congr rfl; intro F fm; symm; apply sum_image
    intro p pm q qm eq; exact (unique fm fm pm qm eq).2

/-- **A named adjacency count is the terminal score of the singleton forests containing that pair.**
Fix any two ranks u and v and a finite directional record. A counted word
must be the unique remaining fragment after all of the recorded ranks are
placed, with u immediately followed by v somewhere in that word. The
number of distinct such words is the weighted score with payoff one exactly
on those singleton forests, and zero elsewhere. No order is imposed on the
other ranks beyond the record itself.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies adjacent letters. The completed-word census is local. Proved here. -/
theorem neighbors (h : List (Bool × Bool)) (u v : ℕ) :
    let target:=fun F : Finset (List ℕ) => F.filter (fun w => [u,v] <:+: w)
    let words:=(forests h).biUnion (fun F => if F.card=1 then target F else ∅)
    words.card=score h (fun F => if F.card=1 then (target F).card else 0) ∧
      ∀ w,w ∈ words ↔ {w} ∈ forests h ∧ [u,v] <:+: w := by
  classical
  intro target words
  have only {F : Forest} (sz : F.card=1) {w : List ℕ} (wm : w ∈ target F) : F={w} := by
    obtain ⟨z,rfl⟩:=card_eq_one.mp sz; have h:=mem_singleton.mp (mem_filter.mp wm).1; rw [h]
  constructor
  · rw [census]; dsimp only [words]; rw [card_biUnion]; swap
    · intro F fm G gm ne; apply disjoint_left.mpr; intro w wf wg
      change w ∈ (if F.card=1 then target F else ∅) at wf
      change w ∈ (if G.card=1 then target G else ∅) at wg
      by_cases f : F.card=1; swap; · simp [f] at wf
      by_cases g : G.card=1; swap; · simp [g] at wg
      rw [ite_eq_left f] at wf; rw [ite_eq_left g] at wg
      exact ne ((only f wf).trans (only g wg).symm)
    apply sum_congr rfl; intro F _; split_ifs <;> simp
  · intro w; constructor
    · intro m; obtain ⟨F,fm,wm⟩:=mem_biUnion.mp m
      split_ifs at wm with one; swap; · contradiction
      exact ⟨(only one wm) ▸ fm,(mem_filter.mp wm).2⟩
    · rintro ⟨m,hit⟩; refine mem_biUnion.mpr ⟨{w},m,?_⟩
      simp [target,hit]

private def width : List Flag → ℕ
  | [] => 0
  | (l,r)::h => ((width h-(if l then 1 else 0))-(if r then 1 else 0))+1

private theorem width_ok (h : List Flag) {F : Forest} (fm : F ∈ forests h) : F.card=width h := by
  induction h generalizing F with
  | nil => have e:=mem_singleton.mp fm; simp [e,width]
  | cons b h ih =>
    obtain ⟨G,gm,m⟩:=mem_biUnion.mp fm; obtain ⟨⟨l,r⟩,ps,rfl⟩:=mem_image.mp m
    obtain ⟨la,rb⟩:=(pairmem ..).mp ps; have cg:=fresh gm
    have no : [] ∉ G := fun m => (cg _ m).1 rfl
    have nz : l++h.length::r ∉ (G.erase l).erase r := by
      intro u; have bad:=(cg _ (mem_of_mem_erase (mem_of_mem_erase u))).2 h.length (by simp); omega
    rw [grow,card_insert_of_notMem nz]; have wg:=ih gm
    cases b with
    | mk L R => cases L <;> cases R
                all_goals simp only [ite_true,Bool.false_eq_true,ite_false,mem_singleton] at la rb
                all_goals simp_all [width,erase_eq_of_notMem,card_erase_of_mem]

/-- **The tally records the predicted fragment width and the number of ordered joins.**
The newest pair of left and right join flags is first. The empty record has
width zero and count one. Each occupied side consumes one available old
fragment; the resulting joined word contributes one to the new width. The
count multiplies the old count by the available ordered choices of sides.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The tally of slot counts is local. Defined here. -/
def tally : List (Bool × Bool) → ℕ × ℕ
  | [] => (0,1)
  | (l,r)::xs => let old:=tally xs
                  let a:=if l then 1 else 0
                  let b:=if r then 1 else 0
                  (old.1-a-b+1,old.2*(if l then old.1 else 1)*(if r then old.1-a else 1))

/-- **Directional slot counts give the exact number of distinct reachable forests.**
The width starts at zero. A recorded left join consumes one old word and a
right join consumes a different one; afterward the new word is present.
For a required left join there are as many choices as the old width, and
for a required right join as many as the old width less the occupied left
slot. Missing sides contribute a factor one. The product of these counts
over the record equals the number of distinct reachable forests. This also
holds for an impossible record, whose product is zero. When the final width
is one, the count is the number of distinct completed words.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word positions. The closed directional count is local. Proved here. -/
theorem productCount (h : List (Bool × Bool)) :
    (forests h).card=(tally h).2 ∧ ∀ F ∈ forests h,F.card=(tally h).1 := by
  classical
  induction h with
  | nil => simp [forests,tally]
  | cons b h ih =>
    obtain ⟨count,sz⟩:=ih
    have all (F : Forest) (m : F ∈ forests h) : [] ∉ F := fun e => (fresh m _ e).1 rfl
    have per (F : Forest) (fm : F ∈ forests h) :
        (opts F b).card=(if b.1 then (tally h).1 else 1)*
        (if b.2 then (tally h).1-(if b.1 then 1 else 0) else 1) := by
      rw [opts,choices F _ b.1 b.2 (all F fm) (by intro l lm; cases e : b.1 <;> simp_all)]
      cases e : b.1 <;> simp [sz F fm]
    have total : (forests (b::h)).card=∑ F ∈ forests h,(opts F b).card := by
      have k : score (b::h) (fun _ => 1)=(forests (b::h)).card := by
        simpa using census (b::h) (fun _ => 1)
      rw [←k,score,census]; simp [opts]
    constructor
    · rw [total,sum_congr rfl per,sum_const,nsmul_eq_mul,Nat.cast_id,count]
      cases b; dsimp [tally]; ring
    · intro F fm; obtain ⟨G,gm,_⟩:=mem_biUnion.mp fm
      have e:=(width_ok h gm).symm.trans (sz G gm); rw [width_ok (b::h) fm]
      cases b; simp [width,tally,e]

/-- **An earlier right end survives precisely when its fragment is not the left join.**
At a fresh rank n choose any permitted pair of sides from a finite forest;
a missing side is empty and two present sides must be distinct. For any
earlier rank u strictly below n there is a fragment ending at u after this
join exactly when some old fragment ending at u was not selected as the
left side. In particular, with a unique such old fragment, that very choice
is forbidden at every intervening rank if u is to precede a later rank.
An old right-side fragment retains its right end inside the joined word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word order. The persistence of a named fragment end is local. Proved here. -/
theorem survives (F : Finset (List ℕ)) (l r : List ℕ) (n u : ℕ) (earlier : u < n)
    (right : r = [] ∨ r ∈ F) (distinct : r ≠ [] → r ≠ l) :
    (∃ w ∈ grow n F l r,w.getLast?=some u) ↔ ∃ w ∈ F,w≠l ∧ w.getLast?=some u := by
  have ends : (l++n::r).getLast?=some u ↔ r.getLast?=some u := by
    cases r with
    | nil => simp [List.getLast?_append,Ne.symm earlier.ne]
    | cons y ys => simp [List.getLast?_append,List.getLast?_cons]
  constructor
  · rintro ⟨w,m,e⟩; rcases mem_insert.mp m with eq|keep
    · subst w; have last:=ends.mp e; have nz : r≠[] := by rintro rfl; contradiction
      exact ⟨r,right.resolve_left nz,distinct nz,last⟩
    · obtain ⟨_,notL⟩:=mem_erase.mp keep; exact ⟨w,(mem_erase.mp notL).2,(mem_erase.mp notL).1,e⟩
  · rintro ⟨w,m,nl,e⟩; by_cases same : w=r
    · subst w; exact ⟨l++n::r,mem_insert_self ..,ends.mpr e⟩
    · exact ⟨w,mem_insert_of_mem (mem_erase.mpr ⟨same,mem_erase.mpr ⟨nl,m⟩⟩),e⟩

end RankFragments
