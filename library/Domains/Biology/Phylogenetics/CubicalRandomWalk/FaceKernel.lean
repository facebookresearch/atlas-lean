/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CubicalRandomWalk.CubeIsometry
public import Mathlib.Data.List.Destutter

/-!
# Averaging over the cubes incident to a face

The average `crossOp` of a function with values in `[0, ∞]` over the cubes incident to a face of the
current cube, and its iterates `recordOp` along a list of sides of the initial cube.

* `recordOp_destutter`: the iterated average only depends on the list without its immediate
  repetitions.
* `sum_crossingWeight_mul_le`: for a function with values in `[0, ∞]`, the iterated average along a
  list, evaluated at the initial cell, is at least the weighted sum over any finite set of crossing
  walks from that cell whose projected sides are that list.
-/

@[expose] public section

open scoped ENNReal

namespace WantedExt.Biology.CubicalRandomWalkWanted

variable {n : ℕ} {X : Type*} [MetricSpace X] {C : CubicalComplex n X}

/-- The side of the current cube that the frame `F` maps onto the side `s` of the initial cube. -/
noncomputable def pullSide (F : Cube n ≃ᵢ Cube n) (s : Fin n × Bool) : Fin n × Bool :=
  (exists_image_sideFace_eq F s).choose

/-- The frame `F` maps the side face `pullSide F s` onto the side face `s`. -/
theorem image_pullSide (F : Cube n ≃ᵢ Cube n) (s : Fin n × Bool) :
    F '' sideFace n (pullSide F s) = sideFace n s :=
  (exists_image_sideFace_eq F s).choose_spec

/-- The average of `g`, a function with values in `[0, ∞]`, over the top cells incident to one face
of the cell `c`, the face on the side that the frame `F` maps onto the side `s` of the initial cube.
At each incident cell, `g` takes as its frame the identification of the atlas followed by `F`. -/
noncomputable def crossOp (A : FaceAtlas C) (s : Fin n × Bool)
    (g : C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞) (c : C.Cell n) (F : Cube n ≃ᵢ Cube n) : ℝ≥0∞ :=
  (A.degree (A.face c (pullSide F s)) : ℝ≥0∞)⁻¹ *
    ∑ j, g (A.neighbor (A.face c (pullSide F s)) j) ((A.identify c (pullSide F s) j).trans F)

/-- The iterated averages `crossOp` of `g` along a list of sides of the initial cube; the average
over the first side of the list is the outermost, and the empty list gives `g`. -/
noncomputable def recordOp (A : FaceAtlas C) (l : List (Fin n × Bool))
    (g : C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞) : C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞ :=
  l.foldr (crossOp A) g

/-- Two cells of one dimension with the same closed cell are equal. -/
private theorem CubicalComplex.eq_of_range_chart_eq {k : ℕ} {c d : C.Cell k}
    (h : Set.range (C.chart k c) = Set.range (C.chart k d)) : c = d := by
  have hd := C.embedding k d
  have hc := C.embedding k c
  -- The open cell of `d` is relatively open and dense in the common closed cell.
  have hV : IsOpen (C.chart k c ⁻¹' (C.chart k d '' cubeInterior k)) := by
    obtain ⟨V, hV, hVe⟩ := hd.isOpen_iff.1 (isOpen_cubeInterior k)
    have : C.chart k c ⁻¹' (C.chart k d '' cubeInterior k) = C.chart k c ⁻¹' V := by
      ext u
      constructor
      · rintro ⟨v, hv, hvu⟩
        rw [← hVe] at hv
        change C.chart k c u ∈ V
        rw [← hvu]; exact hv
      · intro hu
        obtain ⟨v, hv⟩ : C.chart k c u ∈ Set.range (C.chart k d) := h ▸ Set.mem_range_self u
        refine ⟨v, ?_, hv⟩
        rw [← hVe]
        change C.chart k d v ∈ V
        rw [hv]; exact hu
    rw [this]
    exact hV.preimage hc.continuous
  have hne : (C.chart k c ⁻¹' (C.chart k d '' cubeInterior k)).Nonempty := by
    obtain ⟨v, hv⟩ := (dense_cubeInterior k).nonempty_iff.2 ⟨⟨WithLp.toLp 2 fun _ => 0, fun _ => by
      constructor <;> norm_num⟩⟩
    obtain ⟨u, hu⟩ : C.chart k d v ∈ Set.range (C.chart k c) := h ▸ Set.mem_range_self v
    exact ⟨u, v, hv, hu.symm⟩
  obtain ⟨u, ⟨v, hv, hvu⟩, hu⟩ := (dense_cubeInterior k).inter_open_nonempty _ hV hne
  exact eq_of_heq (C.interiors k k c d u v hu hv hvu.symm).2

/-- Two isometries of the cube whose inverses agree on a side face are equal. -/
private theorem isometryEquiv_eq_of_symm_eqOn (s : Fin n × Bool) {F G : Cube n ≃ᵢ Cube n}
    (h : ∀ p ∈ sideFace n s, F.symm p = G.symm p) : F = G := by
  have : F.symm = G.symm := by
    ext1 u
    refine eq_of_forall_dist_sideFace_eq (pullSide F s) fun p hp => ?_
    have hFp : F p ∈ sideFace n s := image_pullSide F s ▸ Set.mem_image_of_mem F hp
    have h1 := h _ hFp
    rw [F.symm_apply_apply] at h1
    calc dist (F.symm u) p = dist (F.symm u) (F.symm (F p)) := by rw [F.symm_apply_apply]
      _ = dist u (F p) := F.symm.dist_eq _ _
      _ = dist (G.symm u) (G.symm (F p)) := (G.symm.dist_eq _ _).symm
      _ = dist (G.symm u) p := by rw [← h1]
  rw [← F.symm_symm, this, G.symm_symm]

private theorem pullSide_trans (I F : Cube n ≃ᵢ Cube n) (s : Fin n × Bool) :
    I '' sideFace n (pullSide (I.trans F) s) = sideFace n (pullSide F s) := by
  have h := image_pullSide (I.trans F) s
  have h2 := image_pullSide F s
  rw [← h2, show ⇑(I.trans F) = F ∘ I from rfl, Set.image_comp] at h
  exact F.injective.image_injective h

private theorem chart_neighbor_eq (A : FaceAtlas C) (c : C.Cell n) (s t : Fin n × Bool)
    (j : Fin (A.degree (A.face c s))) (h : A.identify c s j '' sideFace n t = sideFace n s)
    {p : Cube n} (hp : p ∈ sideFace n t) :
    C.chart n (A.neighbor (A.face c s) j) p = C.chart n c (A.identify c s j p) := by
  have := A.identify_face c s j (A.identify c s j p) (h ▸ Set.mem_image_of_mem _ hp)
  rwa [IsometryEquiv.symm_apply_apply] at this

/-- The side of a neighbouring cube that is identified with the crossed side lies on the crossed
face. -/
private theorem face_neighbor_eq (A : FaceAtlas C) (c : C.Cell n) (s t : Fin n × Bool)
    (j : Fin (A.degree (A.face c s))) (h : A.identify c s j '' sideFace n t = sideFace n s) :
    A.face (A.neighbor (A.face c s) j) t = A.face c s := by
  apply C.eq_of_range_chart_eq
  rw [A.faceImage, A.faceImage, ← h, Set.image_image]
  exact Set.image_congr fun p hp => chart_neighbor_eq A c s t j h hp

private theorem crossOp_crossOp (A : FaceAtlas C) (s : Fin n × Bool)
    (g : C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞) :
    crossOp A s (crossOp A s g) = crossOp A s g := by
  funext c F
  set s' := pullSide F s with hs'
  set φ := A.face c s' with hφ
  have hstep : ∀ j : Fin (A.degree φ),
      crossOp A s g (A.neighbor φ j) ((A.identify c s' j).trans F) = crossOp A s g c F := by
    intro j
    set I := A.identify c s' j with hI
    set c' := A.neighbor φ j with hc'
    set t := pullSide (I.trans F) s with ht
    have hside : I '' sideFace n t = sideFace n s' := pullSide_trans I F s
    have hchart : ∀ p ∈ sideFace n t, C.chart n c' p = C.chart n c (I p) := fun p hp =>
      chart_neighbor_eq A c s' t j hside hp
    have hface : A.face c' t = φ := face_neighbor_eq A c s' t j hside
    -- The faces agree, so do the enumerations of the incident cubes and the frames.
    have key : ∀ (φ' : C.Cell (n - 1)) (T : Fin (A.degree φ') → (Cube n ≃ᵢ Cube n)), φ' = φ →
        (∀ i, ∀ p ∈ sideFace n t, C.chart n (A.neighbor φ' i) ((T i).symm p) =
          C.chart n c' p) →
        (A.degree φ' : ℝ≥0∞)⁻¹ * ∑ i, g (A.neighbor φ' i) ((T i).trans (I.trans F)) =
          (A.degree φ : ℝ≥0∞)⁻¹ * ∑ i, g (A.neighbor φ i) ((A.identify c s' i).trans F) := by
      rintro _ T rfl hT
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [show (T i).trans (I.trans F) = ((T i).trans I).trans F from rfl]
      congr 1
      refine isometryEquiv_eq_of_symm_eqOn s' fun p hp => ?_
      apply (C.embedding n (A.neighbor φ i)).injective
      have hIp : I.symm p ∈ sideFace n t := by
        rw [← hside] at hp
        obtain ⟨p', hp', rfl⟩ := hp
        rwa [I.symm_apply_apply]
      calc C.chart n (A.neighbor φ i) (((T i).trans I).symm p)
          = C.chart n (A.neighbor φ i) ((T i).symm (I.symm p)) := rfl
        _ = C.chart n c' (I.symm p) := hT i _ hIp
        _ = C.chart n c p := by rw [hchart _ hIp, I.apply_symm_apply]
        _ = C.chart n (A.neighbor φ i) ((A.identify c s' i).symm p) :=
          (A.identify_face c s' i p hp).symm
    exact key (A.face c' t) (A.identify c' t) hface fun i p hp => A.identify_face c' t i p hp
  change (A.degree φ : ℝ≥0∞)⁻¹ *
    ∑ j, crossOp A s g (A.neighbor φ j) ((A.identify c s' j).trans F) = _
  rw [Finset.sum_congr rfl fun j _ => hstep j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel, one_mul]
  · exact_mod_cast (A.degree_pos φ).ne'
  · exact ENNReal.natCast_ne_top _

private theorem destutter'_append_singleton {α : Type*} [DecidableEq α] (l : List α) (a s : α) :
    (l ++ [s]).destutter' (· ≠ ·) a =
      if (l.destutter' (· ≠ ·) a).getLast? = some s then l.destutter' (· ≠ ·) a
      else l.destutter' (· ≠ ·) a ++ [s] := by
  induction l generalizing a with
  | nil => by_cases h : a = s <;> simp [h]
  | cons b l ih =>
    rw [List.cons_append, List.destutter'_cons, List.destutter'_cons]
    by_cases h : a = b
    · rw [ite_eq_right (not_not.2 h), ite_eq_right (not_not.2 h), ih]
    · rw [ite_eq_left h, ite_eq_left h, ih, List.getLast?_cons]
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
        (List.getLast?_eq_none_iff.not.2 (List.destutter'_ne_nil (R := (· ≠ ·)) (a := b) l))
      rw [hx]
      simp only [Option.getD_some, Option.some.injEq]
      split_ifs <;> rfl

/-- Removing the immediate repetitions from the list `l ++ [s]` gives the list `l` without its
immediate repetitions, followed by `s` unless that list already ends with `s`. -/
theorem destutter_append_singleton {α : Type*} [DecidableEq α] (l : List α) (s : α) :
    (l ++ [s]).destutter (· ≠ ·) =
      if (l.destutter (· ≠ ·)).getLast? = some s then l.destutter (· ≠ ·)
      else l.destutter (· ≠ ·) ++ [s] := by
  cases l with
  | nil => simp
  | cons a l => exact destutter'_append_singleton l a s

private theorem recordOp_append_singleton (A : FaceAtlas C) (l : List (Fin n × Bool))
    (s : Fin n × Bool) (g : C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞) :
    recordOp A (l ++ [s]) g = recordOp A l (crossOp A s g) := by
  simp [recordOp]

/-- The iterated average along a list of sides equals the iterated average along the list without
its immediate repetitions. -/
theorem recordOp_destutter (A : FaceAtlas C) (l : List (Fin n × Bool))
    (g : C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞) :
    recordOp A (l.destutter (· ≠ ·)) g = recordOp A l g := by
  induction l using List.reverseRecOn generalizing g with
  | nil => rfl
  | append_singleton l s ih =>
    rw [destutter_append_singleton, recordOp_append_singleton, ← ih]
    split_ifs with h
    · obtain ⟨L', hL'⟩ := List.getLast?_eq_some_iff.1 h
      rw [hL', recordOp_append_singleton, recordOp_append_singleton, crossOp_crossOp]
    · rw [recordOp_append_singleton]

private lemma neighbor_congr (A : FaceAtlas C) {φ φ' : C.Cell (n - 1)} (h : φ = φ')
    {j : Fin (A.degree φ)} {j' : Fin (A.degree φ')} (hj : (j : ℕ) = j') :
    A.neighbor φ j = A.neighbor φ' j' := by
  subst h
  rw [Fin.ext hj]

private lemma identify_congr (A : FaceAtlas C) {c c' : C.Cell n} {s s' : Fin n × Bool}
    (h : c = c') (hs : s = s') {j : Fin (A.degree (A.face c s))}
    {j' : Fin (A.degree (A.face c' s'))} (hj : (j : ℕ) = j') :
    A.identify c s j = A.identify c' s' j' := by
  subst h hs
  rw [Fin.ext hj]

/-- Two consecutive crossings of a reduced crossing walk unfold to different sides of the initial
cube. -/
theorem CrossingWalk.projected_ne {A : FaceAtlas C} {c₀ : C.Cell n} (w : CrossingWalk C A c₀)
    {i j : Fin w.steps} (h : (i : ℕ) + 1 = j) : w.projected i ≠ w.projected j := by
  intro heq
  have hs : j.castSucc = i.succ := Fin.ext (by simpa using h.symm)
  have h1 := w.projected_face j
  rw [← heq, ← w.projected_face i, hs, w.unfold_next i,
    show ⇑((A.identify (w.cells i.castSucc) (w.sides i) (w.choices i)).trans
      (w.frames i.castSucc)) = w.frames i.castSucc ∘
        A.identify (w.cells i.castSucc) (w.sides i) (w.choices i) from rfl, Set.image_comp] at h1
  have h2 := (w.frames i.castSucc).injective.image_injective h1
  refine w.nonrepeat i j h ?_
  rw [hs, w.next i]
  exact (face_neighbor_eq A _ _ _ _ h2).symm

private theorem CrossingWalk.eq_of_choices {A : FaceAtlas C} {c₀ : C.Cell n}
    {w w' : CrossingWalk C A c₀}
    (h : w.steps = w'.steps) (hs : ∀ i, w.sides i = w'.sides (Fin.cast h i))
    (hc : ∀ i, (w.choices i : ℕ) = w'.choices (Fin.cast h i)) : w = w' := by
  obtain ⟨r, cells, sides, choices, frames, projected, start, frame_start, next, unfold_next,
    projected_face, nonrepeat⟩ := w
  obtain ⟨r', cells', sides', choices', frames', projected', start', frame_start', next',
    unfold_next', projected_face', nonrepeat'⟩ := w'
  dsimp only at h
  subst h
  dsimp only [Fin.cast_refl, id_eq] at hs hc
  obtain rfl : sides = sides' := funext hs
  have hcells : ∀ i, cells i = cells' i := by
    intro i
    induction i using Fin.induction with
    | zero => rw [start, start']
    | succ i ih => rw [next, next']; exact neighbor_congr A (by rw [ih]) (hc i)
  obtain rfl : cells = cells' := funext hcells
  obtain rfl : choices = choices' := funext fun i => Fin.ext (hc i)
  have hframes : ∀ i, frames i = frames' i := by
    intro i
    induction i using Fin.induction with
    | zero => rw [frame_start, frame_start']
    | succ i ih => rw [unfold_next, unfold_next', ih]
  obtain rfl : frames = frames' := funext hframes
  obtain rfl : projected = projected' := funext fun i =>
    sideFace_injective n ((projected_face i).symm.trans (projected_face' i))
  rfl

/-- There are only countably many reduced crossing walks from a given top cell. -/
instance countable_crossingWalk (A : FaceAtlas C) (c₀ : C.Cell n) :
    Countable (CrossingWalk C A c₀) := by
  let code : CrossingWalk C A c₀ → (r : ℕ) × (Fin r → (Fin n × Bool) × ℕ) := fun w =>
    ⟨w.steps, fun i => (w.sides i, (w.choices i : ℕ))⟩
  refine Function.Injective.countable (f := code) fun w w' h => ?_
  have h1 : w.steps = w'.steps := congrArg Sigma.fst h
  have h2 : ∀ i, (w.sides i, (w.choices i : ℕ)) =
      (w'.sides (Fin.cast h1 i), (w'.choices (Fin.cast h1 i) : ℕ)) := by
    have key : ∀ (r r' : ℕ) (f : Fin r → (Fin n × Bool) × ℕ) (f' : Fin r' → (Fin n × Bool) × ℕ)
        (hr : r = r'), (⟨r, f⟩ : (r : ℕ) × (Fin r → (Fin n × Bool) × ℕ)) = ⟨r', f'⟩ →
        ∀ i, f i = f' (Fin.cast hr i) := by
      rintro r _ f f' rfl hf i
      rw [eq_of_heq (Sigma.mk.inj_iff.1 hf).2]
      rfl
    exact key _ _ _ _ h1 h
  exact CrossingWalk.eq_of_choices h1 (fun i => congrArg Prod.fst (h2 i))
    fun i => congrArg Prod.snd (h2 i)

/-- The crossing walk without its last crossing. -/
private def dropLast {A : FaceAtlas C} {c₀ : C.Cell n} (w : CrossingWalk C A c₀) (r : ℕ)
    (h : w.steps = r + 1) : CrossingWalk C A c₀ where
  steps := r
  cells i := w.cells (Fin.cast (congrArg (· + 1) h.symm) i.castSucc)
  sides i := w.sides (Fin.cast h.symm i.castSucc)
  choices i := w.choices (Fin.cast h.symm i.castSucc)
  frames i := w.frames (Fin.cast (congrArg (· + 1) h.symm) i.castSucc)
  projected i := w.projected (Fin.cast h.symm i.castSucc)
  start := w.start
  frame_start := w.frame_start
  next i := w.next (Fin.cast h.symm i.castSucc)
  unfold_next i := w.unfold_next (Fin.cast h.symm i.castSucc)
  projected_face i := w.projected_face (Fin.cast h.symm i.castSucc)
  nonrepeat i j hij := w.nonrepeat (Fin.cast h.symm i.castSucc) (Fin.cast h.symm j.castSucc) hij

/-- A last crossing over the side `s`: the shorter walk and the choice of the next cube. -/
private abbrev LastStep (A : FaceAtlas C) (c₀ : C.Cell n) (s : Fin n × Bool) : Type _ :=
  (w : CrossingWalk C A c₀) ×
    Fin (A.degree (A.face (w.cells (Fin.last _)) (pullSide (w.frames (Fin.last _)) s)))

private noncomputable def lastTerm {A : FaceAtlas C} {c₀ : C.Cell n} (s : Fin n × Bool)
    (g : C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞) (p : LastStep A c₀ s) : ℝ≥0∞ :=
  crossingWeight p.1 *
    ((A.degree (A.face (p.1.cells (Fin.last _)) (pullSide (p.1.frames (Fin.last _)) s)) : ℝ≥0∞)⁻¹ *
      g (A.neighbor _ p.2) ((A.identify _ _ p.2).trans (p.1.frames (Fin.last _))))

private lemma exists_lastStep {A : FaceAtlas C} {c₀ : C.Cell n} {l : List (Fin n × Bool)}
    {s : Fin n × Bool} (w : CrossingWalk C A c₀) (hw : List.ofFn w.projected = l ++ [s]) :
    ∃ p : LastStep A c₀ s, List.ofFn p.1.projected = l ∧
      (∀ g, crossingWeight w * g (w.cells (Fin.last _)) (w.frames (Fin.last _)) =
        lastTerm s g p) ∧
      ∃ h : w.steps = p.1.steps + 1, p.1 = dropLast w _ h ∧
        w.sides (Fin.cast h.symm (Fin.last _)) = pullSide (p.1.frames (Fin.last _)) s ∧
        (w.choices (Fin.cast h.symm (Fin.last _)) : ℕ) = p.2 := by
  have hlen : w.steps = l.length + 1 := by
    have := congrArg List.length hw
    simpa using this
  set r := l.length with hr
  set w' := dropLast w r hlen with hw'
  set i₀ : Fin w.steps := Fin.cast hlen.symm (Fin.last r) with hi₀
  have hproj : w.projected i₀ = s := by
    have h1 : (List.ofFn w.projected)[(i₀ : ℕ)]'(by simp) = w.projected i₀ := by simp
    rw [← h1]
    simp only [hw]
    simp [hi₀, hr]
  have hside : w.sides i₀ = pullSide (w'.frames (Fin.last r)) s := by
    apply sideFace_injective n
    apply (w.frames i₀.castSucc).injective.image_injective
    have h1 := w.projected_face i₀
    rw [hproj] at h1
    exact h1.trans (image_pullSide (w'.frames (Fin.last r)) s).symm
  have hdeg : A.degree (A.face (w.cells i₀.castSucc) (w.sides i₀)) =
      A.degree (A.face (w'.cells (Fin.last r)) (pullSide (w'.frames (Fin.last r)) s)) := by
    rw [hside]; rfl
  refine ⟨⟨w', Fin.cast hdeg (w.choices i₀)⟩, ?_, fun g => ?_, hlen, rfl, hside, rfl⟩
  · apply List.ext_getElem
    · simp [hw', dropLast, hr]
    · intro i h1 h2
      have h3 : i < w.steps := by omega
      have h4 : (List.ofFn w.projected)[i]'(by simpa using h3) = w.projected ⟨i, h3⟩ := by simp
      have h5 : (List.ofFn w'.projected)[i] = w.projected ⟨i, h3⟩ := by
        simp only [List.getElem_ofFn]; rfl
      rw [h5, ← h4]
      simp only [hw]
      exact List.getElem_append_left h2
  · have hweight : crossingWeight w = crossingWeight w' *
        (A.degree (A.face (w'.cells (Fin.last r)) (pullSide (w'.frames (Fin.last r)) s)) :
          ℝ≥0∞)⁻¹ := by
      rw [← hdeg]
      unfold crossingWeight
      rw [← Fin.prod_congr' _ hlen.symm, Fin.prod_univ_castSucc]
      rfl
    have hcell : w.cells (Fin.last _) = A.neighbor (A.face (w'.cells (Fin.last r))
        (pullSide (w'.frames (Fin.last r)) s)) (Fin.cast hdeg (w.choices i₀)) := by
      have h1 : Fin.last w.steps = i₀.succ := Fin.ext (by simp [hi₀, hlen])
      rw [h1, w.next i₀]
      exact neighbor_congr A (by rw [hside]; rfl) rfl
    have hframe : w.frames (Fin.last _) = (A.identify (w'.cells (Fin.last r))
        (pullSide (w'.frames (Fin.last r)) s) (Fin.cast hdeg (w.choices i₀))).trans
          (w'.frames (Fin.last r)) := by
      have h1 : Fin.last w.steps = i₀.succ := Fin.ext (by simp [hi₀, hlen])
      rw [h1, w.unfold_next i₀]
      exact congrArg (fun I : Cube n ≃ᵢ Cube n => I.trans (w.frames i₀.castSucc))
        (identify_congr A (c' := w'.cells (Fin.last r)) rfl hside
          (j' := Fin.cast hdeg (w.choices i₀)) rfl)
    rw [hweight, hcell, hframe, mul_assoc]
    rfl

/-- Let `g` be a function of a top cell and a frame with values in `[0, ∞]`, and let `T` be a finite
set of reduced crossing walks from `c₀` that all have the list `l` as their list of projected sides.
The sum over the walks `w` in `T` of the weight of `w` times the value of `g` at the last cell and
the last frame of `w` is at most the iterated average of `g` along `l`, evaluated at the cell `c₀`
with the identity as its frame. -/
theorem sum_crossingWeight_mul_le (A : FaceAtlas C) (c₀ : C.Cell n)
    (l : List (Fin n × Bool)) (T : Finset (CrossingWalk C A c₀))
    (hT : ∀ w ∈ T, List.ofFn w.projected = l)
    (g : C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞) :
    ∑ w ∈ T, crossingWeight w * g (w.cells (Fin.last _)) (w.frames (Fin.last _)) ≤
      recordOp A l g c₀ (IsometryEquiv.refl _) := by
  classical
  induction l using List.reverseRecOn generalizing T g with
  | nil =>
    have hzero : ∀ w ∈ T, w.steps = 0 := fun w hw => by simpa using hT w hw
    have hsub : ∀ w ∈ T, ∀ w' ∈ T, w = w' := fun w hw w' hw' =>
      CrossingWalk.eq_of_choices ((hzero w hw).trans (hzero w' hw').symm)
        (fun i => (Fin.cast (hzero w hw) i).elim0) fun i => (Fin.cast (hzero w hw) i).elim0
    rcases T.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · simp
    · have hTw : T = {w} := Finset.eq_singleton_iff_unique_mem.2 ⟨hw, fun w' hw' =>
        hsub w' hw' w hw⟩
      rw [hTw, Finset.sum_singleton]
      have h0 := hzero w hw
      have hl : Fin.last w.steps = 0 := Fin.ext h0
      have : crossingWeight w = 1 := by
        unfold crossingWeight
        have : IsEmpty (Fin w.steps) := by rw [h0]; infer_instance
        exact Finset.prod_of_isEmpty _
      rw [this, one_mul, hl, w.start, w.frame_start]
      rfl
  | append_singleton l s ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · simp
    have : Nonempty (LastStep A c₀ s) := ⟨(exists_lastStep w₀ (hT w₀ hw₀)).choose⟩
    choose! p hpl hpt hph using fun w (hw : w ∈ T) => exists_lastStep w (hT w hw)
    have hinj : Set.InjOn p T := fun w hw w' hw' h => by
      obtain ⟨h1, h2, h3, h4⟩ := hph w hw
      obtain ⟨h1', h2', h3', h4'⟩ := hph w' hw'
      have hst : w.steps = w'.steps := by rw [h1, h1', h]
      have key : ∀ (q q' : LastStep A c₀ s), q = q' → pullSide (q.1.frames (Fin.last _)) s =
          pullSide (q'.1.frames (Fin.last _)) s ∧ (q.2 : ℕ) = q'.2 := by
        rintro q _ rfl; exact ⟨rfl, rfl⟩
      obtain ⟨k1, k2⟩ := key _ _ h
      have hdrop : ∀ (r r' : ℕ) (e : w.steps = r + 1) (e' : w'.steps = r' + 1),
          dropLast w r e = dropLast w' r' e' → ∀ i : ℕ, ∀ hi : i < r, ∀ hi' : i < r',
          w.sides ⟨i, by omega⟩ = w'.sides ⟨i, by omega⟩ ∧
            (w.choices ⟨i, by omega⟩ : ℕ) = w'.choices ⟨i, by omega⟩ := by
        intro r r' e e' hd i hi hi'
        have gen : ∀ (v v' : CrossingWalk C A c₀), v = v' → ∀ (hi : i < v.steps)
            (hi' : i < v'.steps), v.sides ⟨i, hi⟩ = v'.sides ⟨i, hi'⟩ ∧
              (v.choices ⟨i, hi⟩ : ℕ) = v'.choices ⟨i, hi'⟩ := by
          rintro v _ rfl _ _; exact ⟨rfl, rfl⟩
        exact gen _ _ hd hi hi'
      have hd := hdrop _ _ h1 h1' (h2.symm.trans ((congrArg Sigma.fst h).trans h2'))
      have hst' : (p w).1.steps = (p w').1.steps := by rw [h]
      have hall : ∀ i : Fin w.steps, w.sides i = w'.sides (Fin.cast hst i) ∧
          (w.choices i : ℕ) = w'.choices (Fin.cast hst i) := by
        intro i
        by_cases hi : (i : ℕ) < (p w).1.steps
        · exact hd i hi (hst' ▸ hi)
        · have hi2 : i = Fin.cast h1.symm (Fin.last _) := Fin.ext (by
            have := i.2; simp only [Fin.val_cast, Fin.val_last]; omega)
          have hi3 : Fin.cast hst i = Fin.cast h1'.symm (Fin.last _) := Fin.ext (by
            rw [hi2]; simp only [Fin.val_cast, Fin.val_last]; omega)
          rw [hi3]
          subst hi2
          exact ⟨h3.trans (k1.trans h3'.symm), h4.trans (k2.trans h4'.symm)⟩
      exact CrossingWalk.eq_of_choices hst (fun i => (hall i).1) fun i => (hall i).2
    calc ∑ w ∈ T, crossingWeight w * g (w.cells (Fin.last _)) (w.frames (Fin.last _))
        = ∑ w ∈ T, lastTerm s g (p w) := Finset.sum_congr rfl fun w hw => hpt w hw g
      _ = ∑ q ∈ T.image p, lastTerm s g q := (Finset.sum_image hinj).symm
      _ ≤ ∑ q ∈ (T.image fun w => (p w).1).sigma fun _ => Finset.univ, lastTerm s g q := by
          refine Finset.sum_le_sum_of_subset fun q hq => ?_
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hq
          exact Finset.mem_sigma.2 ⟨Finset.mem_image_of_mem _ hw, Finset.mem_univ _⟩
      _ = ∑ w ∈ T.image fun w => (p w).1, crossingWeight w *
            crossOp A s g (w.cells (Fin.last _)) (w.frames (Fin.last _)) := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun w _ => ?_
          unfold crossOp lastTerm
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ recordOp A l (crossOp A s g) c₀ (IsometryEquiv.refl _) := by
          refine ih _ (fun w hw => ?_) _
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
          exact hpl v hv
      _ = _ := by rw [recordOp_append_singleton]

end WantedExt.Biology.CubicalRandomWalkWanted
