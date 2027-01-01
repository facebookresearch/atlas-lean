/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.SplitWord

/-!
# Identities of the Brandt monoid in few letters

The Brandt monoid satisfies the identities `x Y x z Yʳ z = x Yʳ x z Y z` for all words `Y`, where
`Yʳ` is the reversed word. If `x`, `z` and the letters of `Y` are distinct, then no identity `p = q`
of the monoid with `p` shorter than `Y` changes the word `x Y x z Yʳ z`: if the image of `p` under a
substitution is a factor of this word, then replacing it by the image of `q` gives the same word.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

-- The word `x Y x z Yʳ z`, where `Yʳ` is the word `Y` reversed.
def mirrorWord (x z : ℕ) (Y : List ℕ) : List ℕ := [x] ++ Y ++ [x] ++ [z] ++ Y.reverse ++ [z]

/-! ### The identities -/

-- A list containing every pair of values of a word and its reverse.
private def mirrorPairs : List (BrandtMonoid × BrandtMonoid) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (2, 0), (2, 2), (3, 0), (3, 3), (3, 4),
    (4, 0), (4, 3), (4, 4), (5, 5)]

private theorem mirrorPairs_closed : ∀ p ∈ mirrorPairs, ∀ y : BrandtMonoid,
    (y * p.1, p.2 * y) ∈ mirrorPairs := by decide +kernel

private theorem mirrorPairs_eq : ∀ p ∈ mirrorPairs, ∀ x z : BrandtMonoid,
    x * p.1 * x * z * p.2 * z = x * p.2 * x * z * p.1 * z := by decide +kernel

private theorem value_mem_mirrorPairs (t : ℕ → BrandtMonoid) (Y : List ℕ) :
    (value 5 t Y, value 5 t Y.reverse) ∈ mirrorPairs := by
  induction Y with
  | nil => exact (by decide +kernel : ((5 : BrandtMonoid), (5 : BrandtMonoid)) ∈ mirrorPairs)
  | cons y Y ih =>
    have h1 := mirrorPairs_closed _ ih (t y)
    rw [value_cons, List.reverse_cons, value_append brandt_unit]
    have h2 : value 5 t [y] = t y := (brandt_unit _).2
    rwa [h2]

-- The words `x Y x z Yʳ z` and `x Yʳ x z Y z` have the same values in the Brandt monoid.
theorem brandtEq_mirrorWord (x z : ℕ) (Y : List ℕ) :
    BrandtEq (mirrorWord x z Y) (mirrorWord x z Y.reverse) := fun t => by
  have h1 : ∀ i, value 5 t [i] = t i := fun i => (brandt_unit _).2
  simp only [mirrorWord, value_append brandt_unit, h1, List.reverse_reverse]
  exact mirrorPairs_eq _ (value_mem_mirrorPairs t Y) (t x) (t z)

-- Nonempty words with the same values in the Brandt monoid are the two sides of an identity of it.
theorem BrandtEq.sat {u v : List ℕ} (h : BrandtEq u v) (hu : u ≠ []) (hv : v ≠ []) :
    Sat BrandtMonoid u v := fun t => by
  have key : ∀ {w : List ℕ}, w ≠ [] → ev t w = value 5 t w := by
    intro w hw
    obtain ⟨s, hs⟩ := exists_ev_eq t hw
    have h1 := ev_mul_unit_eq_value 5 t w
    rw [hs, ← WithOne.coe_mul, (brandt_unit s).2] at h1
    rw [hs, h1]
  rw [key hu, key hv, h t]

/-! ### A letter in linear position -/

private theorem append_inter (A u v : List ℕ) : (u ++ v) ∩ A = u ∩ A ++ v ∩ A :=
  List.filter_append ..

private theorem mirrorWord_inter {x z : ℕ} {Y A : List ℕ} (hx : x ∉ A) (hz : z ∉ A) :
    mirrorWord x z Y ∩ A = Y ∩ A ++ (Y ∩ A).reverse := by
  simp only [mirrorWord, append_inter, List.inter_cons_of_notMem _ hx,
    List.inter_cons_of_notMem _ hz, List.inter_nil, List.append_nil, List.nil_append]
  congr 1
  simp only [List.inter_def, List.filter_reverse]

-- Let the words `φ c` for the letters `c` of `p`, between `X` and `Z`, form the word
-- `x Y x z Yʳ z`, where `Y` has no repeated letters and contains neither `x` nor `z`. If `c` occurs
-- at least twice in `p`, then `φ c` contains at most one letter of `Y`.
private theorem eq_of_mem_image {x z : ℕ} {Y p X Z : List ℕ} {φ : ℕ → List ℕ} (hY : Y.Nodup)
    (hx : x ∉ Y) (hz : z ∉ Y) (h : X ++ p.flatMap φ ++ Z = mirrorWord x z Y) {c : ℕ}
    (hc : 2 ≤ p.count c) {y y' : ℕ} (hy : y ∈ Y) (hy' : y' ∈ Y) (hyc : y ∈ φ c) (hyc' : y' ∈ φ c) :
    y = y' := by
  -- first for letters in this order in `Y`
  have key : ∀ {y y' : ℕ} {P Q R : List ℕ}, Y = P ++ y :: Q ++ y' :: R → y ∈ φ c → y' ∈ φ c →
      False := by
    intro y y' P Q R hPQ hyc hyc'
    have h1 : Y ∩ [y, y'] = [y, y'] := by
      rw [hPQ]
      exact inter_eq_pair (hPQ ▸ hY) (by simp) (by simp) fun i hi _ => by simpa using hi
    have hyy : y ≠ y' := by
      rintro rfl
      rw [hPQ] at hY
      exact (List.nodup_append.1 hY).2.2 y (by simp) y List.mem_cons_self rfl
    have hx' : x ∉ [y, y'] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      constructor <;> rintro rfl <;> exact hx (by rw [hPQ]; simp)
    have hz' : z ∉ [y, y'] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      constructor <;> rintro rfl <;> exact hz (by rw [hPQ]; simp)
    have h2 : (X ++ p.flatMap φ ++ Z) ∩ [y, y'] = mirrorWord x z Y ∩ [y, y'] := by rw [h]
    rw [mirrorWord_inter hx' hz', h1] at h2
    obtain ⟨A, B, C, rfl⟩ := exists_append_of_two_le_count hc
    have h3 : y ∈ φ c ∩ [y, y'] := List.mem_inter_of_mem_of_mem hyc (by simp)
    have h4 : y' ∈ φ c ∩ [y, y'] := List.mem_inter_of_mem_of_mem hyc' (by simp)
    simp only [List.flatMap_append, List.flatMap_cons, append_inter] at h2
    generalize φ c ∩ [y, y'] = L at h2 h3 h4
    have h5 : 2 ≤ L.length := by
      match L, h3, h4 with
      | [], h3, _ => simp at h3
      | [a], h3, h4 =>
        rw [List.mem_singleton] at h3 h4
        exact absurd (h3.trans h4.symm) hyy
      | _ :: _ :: _, _, _ => simp
    have h6 := congrArg List.length h2
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse] at h6
    have h7 : L.length = 2 := by omega
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 h7
    have h8 : ∀ {l : List ℕ}, l.length = 0 → l = [] := fun h => List.length_eq_zero_iff.1 h
    simp only [List.length_cons, List.length_nil] at h6
    rw [h8 (l := X ∩ [y, y']) (by omega),
      h8 (l := A.flatMap φ ∩ [y, y']) (by omega),
      h8 (l := B.flatMap φ ∩ [y, y']) (by omega),
      h8 (l := C.flatMap φ ∩ [y, y']) (by omega),
      h8 (l := Z ∩ [y, y']) (by omega)] at h2
    simp only [List.nil_append, List.append_nil, List.cons_append, List.reverse_cons,
      List.reverse_nil, List.cons.injEq, and_true] at h2
    exact hyy (h2.1.symm.trans h2.2.2.1)
  by_contra hyy
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hy
  rw [hPQ] at hy'
  rcases List.mem_append.1 hy' with hy' | hy'
  · obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem hy'
    exact key (by rw [hPQ]) hyc' hyc
  · obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem ((List.mem_cons.1 hy').resolve_left (Ne.symm hyy))
    exact key (y := y) (y' := y') (P := P) (Q := Q₁) (R := Q₂) (by rw [hPQ]; simp) hyc hyc'

-- Let the words `φ c` for the letters `c` of `p`, between `X` and `Z`, form the word
-- `x Y x z Yʳ z`, where `Y` has no repeated letters and contains neither `x` nor `z`. If `p` is
-- shorter than `Y`, then some letter of `Y` is in no word `φ c` for a letter `c` that occurs at
-- least twice in `p`.
private theorem exists_linear_letter {x z : ℕ} {Y p X Z : List ℕ} {φ : ℕ → List ℕ} (hY : Y.Nodup)
    (hx : x ∉ Y) (hz : z ∉ Y) (h : X ++ p.flatMap φ ++ Z = mirrorWord x z Y)
    (hp : p.length < Y.length) : ∃ y ∈ Y, ∀ c, 2 ≤ p.count c → y ∉ φ c := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ y, ∃ c, y ∈ Y → 2 ≤ p.count c ∧ y ∈ φ c := by
    intro y
    by_cases hy : y ∈ Y
    · obtain ⟨c, hc⟩ := hcon y hy
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose f hf using h1
  have h2 : (Y.map f).Nodup := by
    refine List.Nodup.map_on (fun y hy y' hy' hyy => ?_) hY
    refine eq_of_mem_image hY hx hz h (hf y hy).1 hy hy' (hf y hy).2 ?_
    rw [hyy]
    exact (hf y' hy').2
  have h3 : Y.map f ⊆ p := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    exact List.count_pos_iff.1 (by have := (hf y hy).1; omega)
  have h4 := (List.subperm_of_subset h2 h3).length_le
  rw [List.length_map] at h4
  omega

/-! ### Lifting a substitution -/

-- Let the renaming `ψ` of letters take `W` to `p.flatMap φ`. If for each letter `c` that occurs at
-- least twice in `p` the word `φ c` is the only word that `ψ` takes to `φ c`, then
-- `W = p.flatMap φ'` for some `φ'` such that `ψ` takes `φ' c` to `φ c` for each letter `c` of `p`.
private theorem exists_lift {ψ : ℕ → ℕ} {φ : ℕ → List ℕ} (p : List ℕ) : ∀ W : List ℕ,
    W.map ψ = p.flatMap φ → (∀ c, 2 ≤ p.count c → ∀ l : List ℕ, l.map ψ = φ c → l = φ c) →
      ∃ φ' : ℕ → List ℕ, W = p.flatMap φ' ∧ ∀ c ∈ p, (φ' c).map ψ = φ c := by
  induction p with
  | nil =>
    intro W hW _
    exact ⟨fun _ => [], by simpa using hW, by simp⟩
  | cons c p ih =>
    intro W hW h
    rw [List.flatMap_cons] at hW
    obtain ⟨W₁, W₂, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hW
    obtain ⟨φ', h3, h4⟩ := ih W₂ h2 fun d hd =>
      h d (hd.trans ((List.sublist_cons_self c p).count_le d))
    by_cases hc : c ∈ p
    · refine ⟨φ', ?_, fun d hd => ?_⟩
      · have h5 := h c (by
          rw [List.count_cons_self]
          have := List.count_pos_iff.2 hc
          omega)
        rw [List.flatMap_cons, h5 _ h1, h5 _ (h4 c hc), ← h3]
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact h4 _ hc
        · exact h4 d hd
    · refine ⟨Function.update φ' c W₁, ?_, fun d hd => ?_⟩
      · rw [List.flatMap_cons, Function.update_self, h3]
        congr 1
        refine List.flatMap_congr fun d hd => ?_
        rw [Function.update_of_ne]
        rintro rfl
        exact hc hd
      · by_cases hdc : d = c
        · rw [hdc, Function.update_self, h1]
        · rw [Function.update_of_ne hdc]
          exact h4 d ((List.mem_cons.1 hd).resolve_left hdc)

private theorem value_flatMap (t : ℕ → BrandtMonoid) (φ : ℕ → List ℕ) (p : List ℕ) :
    value 5 t (p.flatMap φ) = value 5 (fun i => value 5 t (φ i)) p := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [List.flatMap_cons, value_append brandt_unit, value_cons, ih]

-- Let `x`, `z` and the letters of `Y` be distinct, let `p` and `q` have the same values in the
-- Brandt monoid, and let `p` be shorter than `Y`. If replacing each letter `c` of `p` by `φ c` and
-- adding the words `X` and `Z` on the two sides gives `x Y x z Yʳ z`, then the same is true of `q`
-- with the same `φ`, `X` and `Z`.
theorem mirrorWord_eq_of_brandtEq {x z : ℕ} {Y p q X Z : List ℕ} {φ : ℕ → List ℕ} (hxz : x ≠ z)
    (hY : Y.Nodup) (hx : x ∉ Y) (hz : z ∉ Y) (hpq : BrandtEq p q) (hp : p.length < Y.length)
    (h : X ++ p.flatMap φ ++ Z = mirrorWord x z Y) :
    X ++ q.flatMap φ ++ Z = mirrorWord x z Y := by
  obtain ⟨y, hy, hyc⟩ := exists_linear_letter hY hx hz h hp
  obtain ⟨Y₁, Y₂, rfl⟩ := List.append_of_mem hy
  -- two new letters for the two occurrences of `y`
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (x :: z :: (Y₁ ++ y :: Y₂)).toFinset
  obtain ⟨s', hs'⟩ := Infinite.exists_notMem_finset (s :: x :: z :: (Y₁ ++ y :: Y₂)).toFinset
  simp only [List.mem_toFinset, List.mem_cons, List.mem_append, not_or] at hs hs' hx hz
  obtain ⟨sx, sz, s₁, sy, s₂⟩ := hs
  obtain ⟨ss, sx', sz', s₁', sy', s₂'⟩ := hs'
  have hn := List.nodup_append.1 hY
  have hn₂ := List.nodup_cons.1 hn.2.1
  have hD : Distinct x z s s' Y₁ Y₂ := ⟨hxz, Ne.symm sx, Ne.symm sx', Ne.symm sz, Ne.symm sz',
    Ne.symm ss, hx.1, hx.2.2, hz.1, hz.2.2, s₁, s₂, s₁', s₂', hn.1, hn₂.2,
    fun i hi hi' => hn.2.2 i hi i (List.mem_cons_of_mem _ hi') rfl⟩
  let ψ : ℕ → ℕ := fun i => if i = s ∨ i = s' then y else i
  have hψ : ∀ i, i ≠ s → i ≠ s' → ψ i = i := fun i h1 h2 => ite_eq_right (by simp [h1, h2])
  have hψs : ψ s = y := ite_eq_left (Or.inl rfl)
  have hψs' : ψ s' = y := ite_eq_left (Or.inr rfl)
  have hψl : ∀ l : List ℕ, s ∉ l → s' ∉ l → l.map ψ = l := fun l h1 h2 =>
    (List.map_congr_left fun i hi => hψ i (by rintro rfl; exact h1 hi)
      (by rintro rfl; exact h2 hi)).trans (List.map_id l)
  have hmap : (splitWord x z s s' Y₁ Y₂).map ψ = mirrorWord x z (Y₁ ++ y :: Y₂) := by
    simp only [splitWord, mirrorWord, List.map_append, List.map_cons, List.map_nil, hψs, hψs',
      hψ x (Ne.symm sx) (Ne.symm sx'), hψ z (Ne.symm sz) (Ne.symm sz'), List.map_reverse,
      hψl Y₁ s₁ s₁', hψl Y₂ s₂ s₂']
    simp
  -- the factorisation is lifted to the word with the new letters
  rw [← hmap] at h
  obtain ⟨V, Z', hVZ, h1, h2⟩ := List.map_eq_append_iff.1 h.symm
  obtain ⟨X', W, hXW, h3, h4⟩ := List.map_eq_append_iff.1 h1
  obtain ⟨φ', h5, h6⟩ := exists_lift p W h4 fun c hc l hl => by
    have h7 : ∀ i ∈ l, ψ i ≠ y := fun i hi hiy =>
      hyc c hc (hl ▸ hiy ▸ List.mem_map_of_mem hi)
    rw [← hl, hψl l (fun h => h7 s h hψs) fun h => h7 s' h hψs']
  have h7 : BrandtEq (splitWord x z s s' Y₁ Y₂) (X' ++ q.flatMap φ' ++ Z') := fun t => by
    rw [hVZ, hXW, h5]
    simp only [value_append brandt_unit, value_flatMap, hpq _]
  have h8 := congrArg (List.map ψ) (hD.eq_splitWord h7)
  rw [hmap, List.map_append, List.map_append, h2, h3] at h8
  rw [← h8]
  congr 2
  rw [List.map_flatMap]
  exact List.flatMap_congr fun c hc => (h6 c (hpq.mem_of_mem hc)).symm

end MathlibExt.Algebra.SemigroupIdentities.Internal
