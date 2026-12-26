/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Circuit

/-!
# Separating composite faces

A face reading consists of the starting type, the starting label and
the list of the other labels. Besides ordinary tiles, allow rotations
and the concatenation of two closed readings at factored turns. The
first reading must act trivially on colors, and the outgoing factors
must preserve the value at their common type. This gives precisely the
two equalities needed to cut the face at the junctions.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open Equiv Equiv.Perm MulOpposite

variable {D G C L : Type*} {F P J : Perm D} {s : Finset D} {a b d : D}
  {t : D → Bool} {w u : D → G} {xs ys : List D} {R : Bool → G → List G → Prop}

/-- Some starting point on the face at `d` gives a reading accepted by `R`. -/
def Reads (R : Bool → G → List G → Prop) (F : Perm D) (t : D → Bool)
    (w : D → G) (d : D) : Prop :=
  ∃ a xs, Circuit F a xs ∧ F.SameCycle d a ∧ R (t a) (w a) (xs.map w)

/-- Readings may be witnessed from any dart on the same face. -/
theorem Reads.at_dart (h : Reads R F t w a) (e : F.SameCycle a b) : Reads R F t w b := by
  obtain ⟨x, l, c, f, r⟩ := h
  exact ⟨x, l, c, e.symm.trans f, r⟩

variable [Finite D]

/-- On a finite dart type, changing labels and successors off a face preserves its
reading. -/
theorem Reads.keep (h : Reads R F t w a)
    (e : ∀ d, F.SameCycle a d → P d = F d ∧ u d = w d) : Reads R P t u a := by
  obtain ⟨x, l, c, f, r⟩ := h
  have step (d) (hd : d ∈ x :: l) := e d (f.trans (c.mem_iff.mp hd))
  have c' : Circuit P x l := ⟨c.nodup, c.route.congr (fun d hd => (step d hd).1)⟩
  refine ⟨x, l, c', (c'.mem_iff.mp (c.mem_iff.mpr f.symm)).symm, ?_⟩
  rw [(e x f).2, List.map_inj_left.mpr (fun d hd => (step d (List.mem_cons_of_mem x hd)).2)]
  exact r

variable [Group G] [MulAction Gᵐᵒᵖ C] {v : Bool → C → L} {p : D → C}

/-- A reading obtained from tiles by cyclic rotation and gluing together
two readings. The value of a dart of type `i` and color `q` is `v i q`. -/
inductive Mosaic (R : Bool → G → List G → Prop) (v : Bool → C → L) :
    Bool → G → List G → Prop where
  /-- An ordinary face. -/
  | tile {i x l} (h : R i x l) : Mosaic R v i x l
  /-- Read the same cycle starting one dart earlier, flipping its starting type. -/
  | turn {i x y l} (h : Mosaic R v (!i) y (l ++ [x])) : Mosaic R v i x (y :: l)
  /-- Glue at the two starting turns. An even first length makes the types
  agree. The first reading fixes all colors and the outgoing factors
  preserve values of this type. -/
  | glue {i x y z r l k} (odd : l.length % 2 = 1)
      (fix : ∀ q : C, op (z * y * l.prod) • q = q)
      (left : ∀ q : C, v i (op y • q) = v i q)
      (right : ∀ q : C, v i (op r • q) = v i q)
      (first : Mosaic R v i (z * y) l) (second : Mosaic R v i (x * r) k) :
      Mosaic R v i (x * y) (l ++ (z * r) :: k)

/-- Attach values to dart colors using the type at their origin. -/
def values (v : Bool → C → L) (t : D → Bool) (p : D → C) (a : D) := v (t a) (p a)

omit [Finite D] in
/-- A set closed under permutation steps and their inverses contains the
whole cycle of each of its members. Apply `MetaMathlibExt.sameCycle_setoid_le_iff`
to the kernel of the membership predicate. -/
theorem face_mem (h : ∀ d, F d ∈ s ↔ d ∈ s) (ha : a ∈ s) (e : F.SameCycle a b) :
    b ∈ s := by
  have le : SameCycle.setoid F ≤ Setoid.ker (fun x => x ∈ s) :=
    MetaMathlibExt.sameCycle_setoid_le_iff.mpr fun x => propext (h x).symm
  exact Eq.mp (show (a ∈ s) = (b ∈ s) from le e) ha

variable [DecidableEq D]

omit [Group G] in
private theorem cut_cover
    (all : ∀ d ∈ s, Reads R F t w d) (c : Circuit F a (xs ++ b :: ys)) {x y : G}
    (r : R (t a) x (xs.map w)) (k : R (t b) y (ys.map w)) :
    ∀ d ∈ s, Reads R (swap a b * F) t (replacePair a b x y w) d := by
  have hn := List.nodup_append.mp (show ((a :: xs) ++ b :: ys).Nodup from c.nodup)
  have ne := hn.2.2 a (by simp) b (by simp)
  have ab := (segment_append.mp c.route).1.same
  obtain ⟨l, m⟩ := c.cut
  intro d hd
  by_cases had : F.SameCycle a d
  · have e := c.mem_iff.mpr had
    change d ∈ (a :: xs) ++ b :: ys at e
    rcases List.mem_append.mp e with dl | dr
    · refine ⟨a, xs, l, (l.mem_iff.mp dl).symm, ?_⟩
      have le : xs.map (replacePair a b x y w) = xs.map w := by
        apply List.map_inj_left.mpr
        intro z hz
        have za : z ≠ a := fun e => l.nodup.notMem (e ▸ hz)
        have zb := hn.2.2 z (List.mem_cons_of_mem _ hz) b (by simp)
        simp [replacePair, za, zb]
      rw [le]
      simpa [replacePair] using r
    refine ⟨b, ys, m, (m.mem_iff.mp dr).symm, ?_⟩
    have re : ys.map (replacePair a b x y w) = ys.map w := by
      apply List.map_inj_left.mpr
      intro z hz
      have zb : z ≠ b := fun e => m.nodup.notMem (e ▸ hz)
      have za := (hn.2.2 a (by simp) z (List.mem_cons_of_mem _ hz)).symm
      simp [replacePair, za, zb]
    rw [re]
    simpa [replacePair, ne.symm] using k
  apply (all d hd).keep
  intro z hz
  have far (u) (hu : F.SameCycle d u) : u ≠ a ∧ u ≠ b := by
    exact ⟨fun e => had (e ▸ hu.symm), fun e => had (ab.trans (e ▸ hu.symm))⟩
  exact ⟨swap_apply_of_ne_of_ne (far _ hz.apply_right).1 (far _ hz.apply_right).2,
    by simp [replacePair, (far _ hz).1, (far _ hz).2]⟩

private def Smaller (q : Finset D) (P : Perm D) (s : Finset D) (F : Perm D) :=
  q.card < s.card ∨ q.card = s.card ∧ s.card - cycles q P < s.card - cycles s F

private def Improves (R : Bool → G → List G → Prop) (v : Bool → C → L) (p : D → C)
    (s : Finset D) (F J : Perm D) (t : D → Bool) : Prop :=
  ∃ q P u, Smaller q P s F ∧ Diagram q P J t p (values v t p) u ∧
    ∀ d ∈ q, Reads (Mosaic R v) P t u d

omit [DecidableEq D] in
private theorem improve_glue (h : Diagram s F J t p (values v t p) w)
    (all : ∀ d ∈ s, Reads (Mosaic R v) F t w d) (ha : a ∈ s)
    (c : Circuit F a (xs ++ b :: ys)) {x y z r : G} (ea : w a = x * y) (eb : w b = z * r)
    (odd : xs.length % 2 = 1) (fix : ∀ q : C, op (z * y * (xs.map w).prod) • q = q)
    (left : ∀ q : C, v (t a) (op y • q) = v (t a) q)
    (right : ∀ q : C, v (t a) (op r • q) = v (t a) q)
    (first : Mosaic R v (t a) (z * y) (xs.map w))
    (second : Mosaic R v (t a) (x * r) (ys.map w)) : Improves R v p s F J t := by
  classical
  have l := (segment_append.mp c.route).1
  have ab := l.same
  have hb := face_mem h.face ha ab
  have ne : a ≠ b := fun e => c.nodup.notMem (by simp [e])
  have ht := l.same_type ha (fun d => (h.face d).mpr) h.faceType odd
  have pa := h.incoming ha
  have pb := h.incoming hb
  rw [ea, op_mul, mul_smul] at pa
  rw [eb, op_mul, mul_smul] at pb
  have mid : op x • p (F.symm a) = op z • p (F.symm b) := by
    have eq := l.color ha (fun d => (h.face d).mpr) h.step
    rw [← pa] at eq
    have hh := fix (p (F.symm b))
    rw [op_mul, op_mul, mul_smul, mul_smul] at hh
    exact MulAction.injective (op y) (MulAction.injective (op (xs.map w).prod) (eq.trans hh.symm))
  have hv : values v t p a = values v t p b := by
    rw [values, values, ← ht, ← pa, ← pb, left, right, mid]
  obtain ⟨q, sub, hq⟩ := h.cut ha hb ne ab ht hv ea eb mid
  refine ⟨q, _, _, ?_, hq, fun d hd => cut_cover all c first (ht ▸ second) d (sub hd)⟩
  by_cases he : q = s
  · subst q
    have bnd : cycles s (swap a b * F) ≤ s.card := classes_le _ _
    have eq := cycles_split ha hb ne ab
    exact .inr ⟨rfl, by omega⟩
  exact .inl (Finset.card_lt_card (Finset.ssubset_iff_of_subset sub |>.mpr
    (by by_contra! h'; exact he (Finset.Subset.antisymm sub h'))))

omit [DecidableEq D] in
private theorem inspect (h : Diagram s F J t p (values v t p) w)
    (all : ∀ d ∈ s, Reads (Mosaic R v) F t w d) {i x l} (m : Mosaic R v i x l)
    (ha : a ∈ s) (c : Circuit F a xs) (e : F.SameCycle d a)
    (hi : t a = i) (head : w a = x) (tail : xs.map w = l) :
    Reads R F t w d ∨ Improves R v p s F J t := by
  induction m generalizing a xs with
  | tile hr => exact .inl ⟨a, xs, c, e, by rwa [hi, head, tail]⟩
  | turn hm ih =>
    obtain ⟨b, ys, rfl, eb, ey⟩ := List.map_eq_cons_iff.mp tail
    have fab : F a = b := c.route.1
    have hv : t b ≠ t a := fab ▸ h.faceType a ha
    apply ih (a := b) (xs := ys ++ [a]) (fab ▸ (h.face _).mpr ha) (c.rotate (xs := []))
      (fab ▸ e.apply_right) ((Bool.eq_not_of_ne hv).trans (congrArg Bool.not hi)) eb
    simp [ey, head]
  | glue odd fix left right first second =>
    obtain ⟨us, zs, rfl, hu, hz⟩ := List.map_eq_append_iff.mp tail
    obtain ⟨b, vs, rfl, eb, hv⟩ := List.map_eq_cons_iff.mp hz
    subst_vars
    exact .inr (improve_glue h all ha c head eb (by simpa using odd) fix left right first second)

omit [DecidableEq D] in
/-- If every face in a finite offending diagram admits a mosaic reading, cuts give
an offending diagram of ordinary tiles with no more darts than the original.
Partner permutation, types and colors stay fixed. -/
theorem Diagram.normalize {s : Finset D} {F : Perm D} {w : D → G}
    (h : Diagram s F J t p (values v t p) w)
    (all : ∀ d ∈ s, Reads (Mosaic R v) F t w d) :
    ∃ q P u, q.card ≤ s.card ∧ Diagram q P J t p (values v t p) u ∧ ∀ d ∈ q, Reads R P t u d := by
  by_cases good : ∀ d ∈ s, Reads R F t w d
  · exact ⟨_, _, _, le_rfl, h, good⟩
  push Not at good
  obtain ⟨d, hd, no⟩ := good
  obtain ⟨a, xs, c, e, m⟩ := all d hd
  have ha := face_mem h.face hd e
  obtain ⟨q, P, u, lt, hq, cov⟩ := (inspect h all m ha c e rfl rfl rfl).resolve_left no
  obtain ⟨r, Q, y, le, hr, done'⟩ := hq.normalize cov
  exact ⟨r, Q, y, le.trans (lt.elim Nat.le_of_lt (fun h' => h'.1.le)), hr, done'⟩
termination_by (s.card, s.card - cycles s F)
decreasing_by
  rcases lt with low | ⟨eq, low⟩
  · exact Prod.Lex.left _ _ low
  rw [eq]
  exact Prod.Lex.right _ low

end MathlibExt.GroupTheory.PeriodicStabilizer
