/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FragmentedRay.Fold

/-!
# Port tables determine the action

From each arrival we run up to the next distinct port. From the initial point we first run to
a tile endpoint and then perform one such jump. An answer at time `n` needs no further lookup,
even if that time is also an arrival. The code need only be interpreted on actual paths.
-/

@[expose] public section
noncomputable section
namespace FragmentedRay.Word

/-- The time, direction, and layer of a possible arrival at or before `n`. -/
abbrev Key (n : ℕ) := Fin (n + 1) × Bool × Fin 5

/-- The two seam colors, initial site offset, and layer in a tile of width `2^k`. -/
abbrev Initial (k : ℕ) := Option (Fin 4) × Option (Fin 4) × Fin (2 ^ k) × Fin 5

/-- Time, shifted signed position relative to the input bond, and layer of the stopped path. -/
abbrev Answer (n k : ℕ) := Fin (n + 1) × Fin (4 * 2 ^ k + 1) × Fin 5

/-- A total initial table and `m` optional arrival rows, each keyed by an arrival and
holding one answer per possible color of the old seam, including the missing seam. -/
abbrev Code (n k m : ℕ) := (Initial k → Answer n k) ×
  (Fin m → Option (Key n × (Option (Fin 4) → Answer n k)))

variable {p q : Point} {z v : ℤ} {k n i m : ℕ} {w u : Word}

private def At (x : Point) (z : ℤ) (d : Bool) : Prop :=
  (x.1 : ℤ) - z = if d then 0 else -1

private def Arrived (w : Word) (p : Point) (n k i : ℕ) : Prop :=
  ∃ z : ℤ, 2 ^ k ∣ z ∧ ∃ d : Bool, At (w.path p i) z d ∧
    (i, d, (w.path p i).2) ∈ w.arrivals n k

private def jump (w : Word) (p : Point) (z : ℤ) (n k i : ℕ) :=
  stop (w.path p) z (-(2 ^ k)) (2 ^ k - 1) i n

private def start (w : Word) (p : Point) (z : ℤ) (n k : ℕ) :=
  let t := stop (w.path p) z 0 (2 ^ k - 1) 0 n
  if t = n then n else
    w.jump p (if (w.path p t).1 - z = 0 then z else z + 2 ^ k) n k t

private def pack (n k i : ℕ) (z : ℤ) (x : Point) : Answer n k :=
  (Fin.ofNat (n + 1) i, Fin.ofNat (4 * 2 ^ k + 1) ((x.1 : ℤ) - z + 2 * 2 ^ k).toNat, x.2)

private def Good (w : Word) (p : Point) (z : ℤ) (n k t : ℕ) : Prop :=
  t ≤ n ∧ -(2 * 2 ^ k) ≤ (w.path p t).1 - z ∧ (w.path p t).1 - z ≤ 2 * 2 ^ k ∧
    (t = n ∨ w.Arrived p n k t)

private theorem pack_inj {t s : ℕ} (ht : w.Good p z n k t) (hs : u.Good p z n k s)
    (h : pack n k t z (w.path p t) = pack n k s z (u.path p s)) :
    t = s ∧ w.path p t = u.path p s := by
  have small {x : Point} (l : -(2 * 2 ^ k) ≤ (x.1 : ℤ) - z) (r : (x.1 : ℤ) - z ≤ 2 * 2 ^ k) :
      ((x.1 : ℤ) - z + 2 * 2 ^ k).toNat < 4 * 2 ^ k + 1 := by
    have : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by simp
    omega
  obtain ⟨a, b, e, _⟩ := ht
  obtain ⟨f, g, j, _⟩ := hs
  simp only [pack, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le a),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le f), Nat.mod_eq_of_lt (small b e),
    Nat.mod_eq_of_lt (small g j)] at h
  exact ⟨h.1, Prod.ext (by omega) (Fin.ext h.2.2)⟩

private theorem jump_good {d : Bool} (hk : 2 ≤ k) (hi : i ≤ n) (hz : 2 ^ k ∣ z)
    (h : At (w.path p i) z d) :
    w.Good p z n k (w.jump p z n k i) ∧ (i < n → i < w.jump p z n k i) := by
  have hL : (1 : ℤ) < 2 ^ k := one_lt_pow₀ (by decide) (by omega)
  have old : (w.path p i).1 - z = 0 ∨ (w.path p i).1 - z = -1 := by
    unfold At at h
    split at h <;> omega
  have bounds := stop_bounds (p := w.path p) (z := z) (a := -(2 ^ k)) (b := 2 ^ k - 1)
    hi (by omega) (w.speed p)
  obtain ⟨l, r, exit, _⟩ := stop_spec (w.path p) z (-(2 ^ k)) (2 ^ k - 1) hi
  unfold jump Good
  refine ⟨⟨r, by omega, by omega, ?_⟩, ?_⟩
  · rcases bounds.2.2 with a | a | a
    · obtain ⟨s, _, tr⟩ := stop_crosses hL hi old (w.speed p) true
        (by simp only [along, ↓reduceIte]; omega)
      exact Or.inr ⟨z - 2 ^ k, dvd_sub hz (dvd_refl _), true,
        by simp only [At, ↓reduceIte]; omega, mem_arrivals hk hz r tr⟩
    · obtain ⟨s, _, tr⟩ := stop_crosses hL hi old (w.speed p) false a
      exact Or.inr ⟨z + 2 ^ k, dvd_add hz (dvd_refl _), false,
        by simp only [At, Bool.false_eq_true, ↓reduceIte]; omega, mem_arrivals hk hz r tr⟩
    · exact Or.inl a
  · intro lt
    exact l.lt_of_ne fun e => by rw [← e] at exit; omega

private theorem start_good (hk : 2 ≤ k) (hz : 2 ^ k ∣ z)
    (h : 0 ≤ (p.1 : ℤ) - z ∧ (p.1 : ℤ) - z < 2 ^ k) :
    w.Good p z n k (w.start p z n k) := by
  have hL : (1 : ℤ) < 2 ^ k := one_lt_pow₀ (by decide) (by omega)
  have bounds := stop_bounds (p := w.path p) (z := z) (a := 0) (b := 2 ^ k - 1)
    (Nat.zero_le n) (by change 0 ≤ (p.1 : ℤ) - z ∧ _; exact ⟨h.1, show (p.1 : ℤ) - z ≤ _ by omega⟩)
    (w.speed p)
  obtain ⟨_, le, _, _⟩ := stop_spec (w.path p) z 0 (2 ^ k - 1) (Nat.zero_le n)
  unfold start
  generalize stop (w.path p) z 0 (2 ^ k - 1) 0 n = t at *
  dsimp only
  split
  next e => subst t; exact ⟨le_rfl, by omega, by omega, .inl rfl⟩
  next e =>
    split
    next a => exact (jump_good (d := true) hk le hz a).1
    next a =>
      have atZ : At (w.path p t) (z + 2 ^ k) false := by
        simp only [At, Bool.false_eq_true, ↓reduceIte]
        omega
      obtain ⟨r, _, _, endpt⟩ := (jump_good hk le (dvd_add hz (dvd_refl _)) atZ).1
      have b' := stop_bounds (p := w.path p) (z := z + 2 ^ k) (a := -(2 ^ k))
        (b := 2 ^ k - 1) le (by omega) (w.speed p)
      unfold jump at *
      exact ⟨r, by omega, by omega, endpt⟩

private theorem jump_eq (hk : 2 ≤ k) (hi : i ≤ n) (hz : 2 ^ k ∣ z) (hv : 2 ^ k ∣ v)
    (hc : dye z = dye v) (he : relative z (w.path p i) = relative v (w.path q i)) :
    let s := w.jump p z n k i
    let t := w.jump q v n k i
    s = t ∧ relative z (w.path p s) = relative v (w.path q t) := by
  exact w.locality (by omega : 0 < k) hz hv le_rfl (by omega) (fun _ _ => hc) hi he

private theorem start_eq (hk : 2 ≤ k) (hz : 2 ^ k ∣ z) (hv : 2 ^ k ∣ v)
    (hl : dye z = dye v) (hr : dye (z + 2 ^ k) = dye (v + 2 ^ k))
    (he : relative z p = relative v q) :
    let s := w.start p z n k
    let t := w.start q v n k
    s = t ∧ relative z (w.path p s) = relative v (w.path q t) := by
  obtain ⟨e, h⟩ := w.locality (p := p) (q := q) (a := 0) (b := 2 ^ k - 1)
    (by omega : 0 < k) hz hv (neg_nonpos.mpr (by positivity))
    (by omega) (fun h _ => (lt_irrefl _ h).elim) (Nat.zero_le n) he
  obtain ⟨_, ht, _, _⟩ := stop_spec (w.path q) v 0 (2 ^ k - 1) (Nat.zero_le n)
  unfold start
  rw [e] at h ⊢
  generalize stop (w.path q) v 0 (2 ^ k - 1) 0 n = t at *
  dsimp only
  split
  next h' => rw [h'] at h; exact ⟨rfl, h⟩
  next =>
    have ex : (w.path p t).1 - z = (w.path q t).1 - v := congrArg Prod.fst h
    rw [ex]
    split
    · exact jump_eq hk ht hz hv hl h
    · have r (a : Point) (b : Point) : relative (z + 2 ^ k) a = relative (v + 2 ^ k) b ↔
          relative z a = relative v b := by
        simp only [relative, Prod.mk.injEq]
        omega
      obtain ⟨eq, hp⟩ := jump_eq hk ht (dvd_add hz (dvd_refl _)) (dvd_add hv (dvd_refl _))
        hr ((r _ _).mpr h)
      exact ⟨eq, (r _ _).mp hp⟩

private def Tables (n k : ℕ) := (Initial k → Answer n k) ×
  (Key n → Option (Fin 4) → Answer n k)

private def Matches (w : Word) (n k : ℕ) (T : Tables n k) : Prop :=
  (∀ (p : Point) (z : ℤ) (x : Fin (2 ^ k)), 2 ^ k ∣ z → (p.1 : ℤ) - z = x.val →
    T.1 (dye z, dye (z + 2 ^ k), x, p.2) =
      pack n k (w.start p z n k) z (w.path p (w.start p z n k))) ∧
  ∀ (p : Point) (z : ℤ) (i : Fin (n + 1)) (d : Bool),
    2 ^ k ∣ z → At (w.path p i.val) z d →
    T.2 (i, d, (w.path p i.val).2) (dye z) =
      pack n k (w.jump p z n k i.val) z (w.path p (w.jump p z n k i.val))

private theorem tables (w : Word) (n : ℕ) (hk : 2 ≤ k) : ∃ T, w.Matches n k T := by
  classical
  have row {X : Type} (P : X → Prop) (f : X → Answer n k)
      (h : ∀ a b, P a → P b → f a = f b) : ∃ r, ∀ a, P a → r = f a := by
    by_cases hx : ∃ a, P a
    · obtain ⟨a, ha⟩ := hx
      exact ⟨f a, fun b hb => h a b ha hb⟩
    · exact ⟨default, fun a ha => (hx ⟨a, ha⟩).elim⟩
  have init (a : Initial k) := row (fun x : Point × ℤ => 2 ^ k ∣ x.2 ∧ dye x.2 = a.1 ∧
      dye (x.2 + 2 ^ k) = a.2.1 ∧ (x.1.1 : ℤ) - x.2 = a.2.2.1.val ∧ x.1.2 = a.2.2.2)
    (fun x => pack n k (w.start x.1 x.2 n k) x.2 (w.path x.1 (w.start x.1 x.2 n k)))
    (by
      rintro ⟨p, z⟩ ⟨q, v⟩ ⟨hz, l, r, e, f⟩ ⟨hv, l', r', e', f'⟩
      obtain ⟨u, h⟩ := start_eq (w := w) (n := n) (p := p) (q := q) hk hz hv
        (l.trans l'.symm) (r.trans r'.symm) (Prod.ext (e.trans e'.symm) (f.trans f'.symm))
      simp only [relative, Prod.mk.injEq] at h
      simp only [pack, u] at h ⊢
      rw [h.1, h.2])
  have port (a : Key n) (c : Option (Fin 4)) := row
    (fun x : Point × ℤ => 2 ^ k ∣ x.2 ∧ dye x.2 = c ∧ At (w.path x.1 a.1.val) x.2 a.2.1 ∧
      (w.path x.1 a.1.val).2 = a.2.2)
    (fun x => pack n k (w.jump x.1 x.2 n k a.1.val) x.2
      (w.path x.1 (w.jump x.1 x.2 n k a.1.val)))
    (by
      rintro ⟨p, z⟩ ⟨q, v⟩ ⟨hz, l, e, f⟩ ⟨hv, l', e', f'⟩
      unfold At at e e'
      obtain ⟨u, h⟩ := jump_eq (w := w) (p := p) (q := q) hk (Nat.le_of_lt_succ a.1.isLt)
        hz hv (l.trans l'.symm) (Prod.ext (e.trans e'.symm) (f.trans f'.symm))
      simp only [relative, Prod.mk.injEq] at h
      simp only [pack, u] at h ⊢
      rw [h.1, h.2])
  choose I hI using init
  choose J hJ using port
  refine ⟨(I, J), ?_, ?_⟩
  · intro p z x hz hx
    exact hI _ (p, z) ⟨hz, rfl, rfl, hx, rfl⟩
  · intro p z i d hz hp
    exact hJ _ _ (p, z) ⟨hz, rfl, hp, rfl⟩

private def Records (w : Word) (c : Code n k m) : Prop :=
  ∃ T : Tables n k, w.Matches n k T ∧ c.1 = T.1 ∧
    (∀ a : Key n, (a.1.val, a.2) ∈ w.arrivals n k → ∃ j, c.2 j = some (a, T.2 a)) ∧
    ∀ j a f, c.2 j = some (a, f) → f = T.2 a

private theorem encode (w : Word) (hk : 2 ≤ k) (h : (w.arrivals n k).card ≤ m) :
    ∃ c : Code n k m, w.Records c := by
  obtain ⟨T, ht⟩ := w.tables n hk
  let S := w.arrivals n k
  let key := fun a : Token => ((Fin.ofNat (n + 1) a.1, a.2) : Key n)
  let row := fun a : Token => (key a, T.2 (key a))
  let f := fun j : Fin m => if hj : j.val < S.card then
    some (row (S.equivFin.symm ⟨j.val, hj⟩).val) else none
  refine ⟨(T.1, f), T, ht, rfl, ?_, ?_⟩
  · intro a ha
    let b : S := ⟨(a.1.val, a.2), ha⟩
    refine ⟨(S.equivFin b).castLE h, ?_⟩
    have he : key b.val = a := by
      exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt a.1.isLt)) rfl
    simp [f, row, (S.equivFin b).isLt, he]
  · intro j a g e
    change f j = some (a, g) at e
    unfold f at e
    split at e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      rfl
    · contradiction

private theorem compare {c : Code n k m} (hk : 2 ≤ k) (hw : w.Records c) (hu : u.Records c) :
    w.prefix n = u.prefix n := by
  obtain ⟨T, hT, eT, rows, _⟩ := hw
  obtain ⟨U, hU, eU, _, lookup⟩ := hu
  apply Equiv.Perm.ext
  intro p
  have finish (i : ℕ) (hi : i ≤ n) (a : i = n ∨ w.Arrived p n k i)
      (e : w.path p i = u.path p i) : w.path p n = u.path p n := by
    generalize hm : n - i = r
    induction r using Nat.strong_induction_on generalizing i with
    | ind r ih =>
      rcases hi.eq_or_lt with rfl | lt
      · exact e
      obtain ⟨z, hz, d, old, valid⟩ := a.resolve_left lt.ne
      let t : Fin (n + 1) := ⟨i, by omega⟩
      let a : Key n := (t, d, (w.path p i).2)
      obtain ⟨j, hj⟩ := rows a valid
      have h₁ := hT.2 p z t d hz old
      have old' : At (u.path p i) z d := e ▸ old
      have h₂ := hU.2 p z t d hz old'
      have same : T.2 (t, d, (w.path p i).2) = U.2 (t, d, (w.path p i).2) := lookup j _ _ hj
      change T.2 (t, d, (w.path p i).2) _ = _ at h₁
      rw [same, e] at h₁
      obtain ⟨g, step⟩ := jump_good hk lt.le hz old
      obtain ⟨f, _⟩ := jump_good hk lt.le hz old'
      obtain ⟨eq, agree⟩ := pack_inj g f (h₁.symm.trans h₂)
      rw [← eq] at agree
      have := step lt
      exact ih (n - w.jump p z n k i) (by omega) _ g.1 g.2.2.2 agree rfl
  have pos : 0 < (2 : ℕ) ^ k := by positivity
  let x : Fin (2 ^ k) := ⟨p.1 % 2 ^ k, Nat.mod_lt _ pos⟩
  let z := (2 : ℤ) ^ k * (p.1 / 2 ^ k : ℕ)
  have hz : 2 ^ k ∣ z := dvd_mul_right _ _
  have hx : (p.1 : ℤ) - z = x.val := by
    rw [sub_eq_iff_eq_add]
    unfold z x
    push_cast
    exact_mod_cast (Nat.mod_add_div p.1 (2 ^ k)).symm
  have b : 0 ≤ (p.1 : ℤ) - z ∧ (p.1 : ℤ) - z < 2 ^ k := by
    rw [hx]
    exact ⟨by positivity, by exact_mod_cast x.isLt⟩
  have e := hT.1 p z x hz hx
  rw [← eT, eU, hU.1 p z x hz hx] at e
  have g := start_good (w := w) (n := n) hk hz b
  obtain ⟨same, agree⟩ := pack_inj g (start_good hk hz b) e.symm
  rw [← same] at agree
  exact finish _ g.1 g.2.2.2 agree

/-- If `k ≥ 2` and every word has at most `m` arrival records at level `k` through time
`n`, the ball of radius `n` for the ray family has at most as many elements as codes. -/
theorem ball_le_codes (hk : 2 ≤ k) (h : ∀ w : Word, (w.arrivals n k).card ≤ m) :
    Nat.card {g : rayGroup // family.wordLength g ≤ n} ≤ Nat.card (Code n k m) := by
  let A := {g : rayGroup // family.wordLength g ≤ n}
  choose W hW using fun g : A => represent g.property
  choose f hf using fun g : A => (W g).encode hk (h (W g))
  apply Nat.card_le_card_of_injective f
  intro a b e
  have he := hf a
  rw [e] at he
  exact Subtype.ext (Subtype.ext ((hW a).symm.trans ((compare hk he (hf b)).trans (hW b))))

end FragmentedRay.Word
