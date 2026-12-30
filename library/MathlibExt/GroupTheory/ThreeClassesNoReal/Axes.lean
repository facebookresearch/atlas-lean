/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Translations of a discrete tree

Use distances rather than paths: from a vertex there is a unique neighbor closer to a
specified different vertex. For actions without inversions, a fixed-point-free element
translates a line. When the group is torsion-free and long segments have trivial pointwise
stabilizer, the translations of this line form a malnormal cyclic subgroup.
-/

namespace MathlibExt.GroupTheory.ThreeClassesNoReal

variable {G V : Type*} [Group G]

/-- A subgroup is malnormal if only its members can conjugate a nonidentity member back
into the subgroup. -/
@[expose] public def Malnormal (A : Subgroup G) : Prop :=
  ∀ ⦃x : G⦄, x ∈ A → x ≠ 1 → ∀ h : G, h * x * h⁻¹ ∈ A → h ∈ A

/-- An integer-valued tree metric. Edges have length one, and moving along an edge changes
any distance by one. There is a unique first step toward any other vertex. -/
public structure TreeMetric (V : Type*) where
  /-- Distance in edges. -/
  d : V → V → ℕ
  zero : ∀ {x y}, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  step : ∀ {x y}, d x y = 1 → ∀ z, d x z + 1 = d y z ∨ d y z + 1 = d x z
  down : ∀ {x z}, x ≠ z → ∃ y, d x y = 1 ∧ d y z + 1 = d x z
  unique : ∀ {x y w z}, d x y = 1 → d x w = 1 → d y z < d x z → d w z < d x z → y = w

namespace TreeMetric

variable (T : TreeMetric V)

private lemma self (x : V) : T.d x x = 0 := T.zero.mpr rfl

private lemma first {x p q : V} (h : T.d x q = T.d x p + T.d p q)
    {y : V} (hy : T.d y p + 1 = T.d x p) : T.d y q < T.d x q := by
  have := T.triangle y p q
  omega

-- Segments that overlap on a nonempty interval in the same direction concatenate.
private lemma join {p q y z : V} (hpq : p ≠ q)
    (hy : T.d y q = T.d y p + T.d p q) (hz : T.d p z = T.d p q + T.d q z) :
    T.d y z = T.d y p + T.d p z := by
  by_cases e : y = p
  · subst y; simp [T.self]
  obtain ⟨w, hyw, hw⟩ := T.down e
  have hwq : T.d w q = T.d w p + T.d p q := by
    have := T.triangle w p q
    have := T.triangle y w q
    omega
  have ih := join hpq hwq hz
  have hne : w ≠ q := by
    intro e'
    have := T.zero.mpr e'
    exact hpq (T.zero.mp (by omega))
  obtain ⟨v, hwv, hv⟩ := T.down hne
  rcases T.step hyw z with h | h
  · have hwz : T.d w z = T.d w q + T.d q z := by omega
    have ey := T.unique ((T.symm w y).trans hyw) hwv (by exact Nat.lt_of_succ_le h.le)
      (T.first hwz hv)
    subst v
    omega
  · omega
termination_by T.d y p

private lemma minimum {X : Type*} [Nonempty X] (f : X → ℕ) : ∃ x, ∀ y, f x ≤ f y := by
  classical
  have h : ∃ n, ∃ x, f x = n := ⟨_, Classical.arbitrary X, rfl⟩
  obtain ⟨x, hx⟩ := Nat.find_spec h
  exact ⟨x, fun y ↦ hx.le.trans (Nat.find_min' h ⟨y, rfl⟩)⟩

private lemma ray (f : ℕ → V) (adj : ∀ i, T.d (f i) (f (i + 1)) = 1)
    (nb : ∀ i, f i ≠ f (i + 2)) (x : V) (h : T.d (f 0) x ≤ T.d (f 1) x) (n : ℕ) :
    T.d (f n) x = T.d (f 0) x + n := by
  suffices ∀ i, T.d (f (i + 1)) x = T.d (f i) x + 1 by
    induction n with
    | zero => rfl
    | succ n ih => rw [this, ih, Nat.add_assoc]
  intro i
  induction i with
  | zero =>
    change T.d (f 1) x = _
    have h' : T.d (f 0) x + 1 = T.d (f 1) x ∨ T.d (f 1) x + 1 = T.d (f 0) x :=
      T.step (adj 0) x
    omega
  | succ i ih =>
    rcases T.step (adj (i + 1)) x with h' | h'
    · exact h'.symm
    · exact (nb i (T.unique (z := x) ((T.symm _ _).trans (adj i)) (adj (i + 1))
        (by omega) (Nat.lt_of_succ_le h'.le))).elim

private def Line (f : ℤ → V) : Prop := ∀ i j, T.d (f i) (f j) = (i - j).natAbs

private lemma along {f : ℤ → V} (adj : ∀ i, T.d (f i) (f (i + 1)) = 1)
    (nb : ∀ i, f i ≠ f (i + 2)) (x : V) (i : ℤ) (hi : ∀ j, T.d (f i) x ≤ T.d (f j) x)
    (j : ℤ) : T.d (f j) x = T.d (f i) x + (j - i).natAbs := by
  rcases le_total i j with h | h
  · have := T.ray (fun n ↦ f (i + n)) (fun n ↦ by simpa [add_assoc] using adj (i + n))
      (fun n ↦ by simpa [add_assoc] using nb (i + n)) x (by simpa using hi (i + 1)) (j - i).natAbs
    simpa only [Nat.cast_zero, add_zero, show i + ↑(j - i).natAbs = j by omega] using this
  · have := T.ray (fun n ↦ f (i - n)) (fun n ↦ by
        simpa only [show i - ↑(n + 1 : ℕ) + 1 = i - n by omega] using
          (T.symm _ _).trans (adj (i - ↑(n + 1 : ℕ))))
      (fun n ↦ by
        simpa only [show i - ↑(n + 2 : ℕ) + 2 = i - n by omega] using
          (nb (i - ↑(n + 2 : ℕ))).symm)
      x (by simpa using hi (i - 1)) (j - i).natAbs
    simpa only [Nat.cast_zero, sub_zero, show i - ↑(j - i).natAbs = j by omega] using this

private lemma line_of_steps {f : ℤ → V} (adj : ∀ i, T.d (f i) (f (i + 1)) = 1)
    (nb : ∀ i, f i ≠ f (i + 2)) : T.Line f := by
  intro j i
  simpa [T.self] using T.along adj nb (f i) i (by simp [T.self]) j

variable [MulAction G V]

/-- An action by isometries of a tree that does not interchange adjacent vertices. -/
public structure Action (G : Type*) [Group G] [MulAction G V] : Prop where
  isometry : ∀ (g : G) x y, T.d (g • x) (g • y) = T.d x y
  noFlip : ∀ (g : G) x, T.d x (g • x) = 1 → g • g • x ≠ x

namespace Action

variable {T} (a : T.Action G) {g : G} {k : ℕ}

include a

private lemma inv_dist (g : G) (x y : V) : T.d x (g⁻¹ • y) = T.d (g • x) y := by
  rw [← a.isometry g x (g⁻¹ • y), smul_inv_smul]

private lemma move (hm : ∀ x, k ≤ T.d x (g • x)) {x y : V}
    (he : T.d x y = 1) (hy : T.d y (g • x) + 1 = k) :
    T.d y (g • y) = k ∧ T.d x (g⁻¹ • y) + 1 = k := by
  have h := T.triangle y (g • x) (g • y)
  rw [a.isometry, he] at h
  rw [a.inv_dist, T.symm (g • x) y]
  have := hm y
  omega

private lemma distinct (hm : ∀ x, k ≤ T.d x (g • x)) {x y : V}
    (hx : T.d x (g • x) = k) (he : T.d x y = 1) (hy : T.d y (g • x) + 1 = k)
    (hb : T.d y (g⁻¹ • x) + 1 = k) : False := by
  have h := (a.move hm he hy).1
  rw [a.inv_dist, T.symm] at hb
  by_cases e : x = g • y
  · rw [e, T.self] at hb
    have ey := T.zero.mp (show T.d y (g • x) = 0 by omega)
    exact a.noFlip g x (by omega) (by rw [← ey, ← e])
  obtain ⟨w, hw, hw'⟩ := T.down e
  have hwg : T.d w (g • x) < T.d x (g • x) := by
    have := T.triangle w (g • y) (g • x)
    rw [a.isometry, T.symm y x, he] at this
    omega
  have := T.unique he hw (show T.d y (g • x) < T.d x (g • x) by omega) hwg
  subst w
  omega

private lemma exists_line [Nonempty V] (hg : ∀ x : V, g • x ≠ x) :
    ∃ (f : ℤ → V) (k : ℤ), T.Line f ∧ k ≠ 0 ∧ ∀ i, g • f i = f (i + k) := by
  obtain ⟨x, hm⟩ := minimum (fun y : V ↦ T.d y (g • y))
  let k := T.d x (g • x)
  have hk : k ≠ 0 := fun e ↦ hg x (T.zero.mp e).symm
  let S := {y : V // T.d y (g • y) = k}
  have hi (y : V) : T.d y (g⁻¹ • y) = T.d y (g • y) := by rw [a.inv_dist, T.symm]
  have hm' (y : V) : k ≤ T.d y (g⁻¹ • y) := (hi y).symm ▸ hm y
  have aux (s : G) (hs : ∀ y, k ≤ T.d y (s • y))
      (he : ∀ y, T.d y (s • y) = T.d y (g • y)) (y : S) :
      ∃ z : S, T.d y.val z.val = 1 ∧ T.d z.val (s • y.val) + 1 = k := by
    have hy := (he y.val).trans y.property
    obtain ⟨z, h₁, h₂⟩ := T.down (show y.val ≠ s • y.val from fun e ↦
      hk (hy.symm.trans (T.zero.mpr e)))
    rw [hy] at h₂
    exact ⟨⟨z, (he z).symm.trans (a.move hs h₁ h₂).1⟩, h₁, h₂⟩
  choose u hu du using aux g hm (fun _ ↦ rfl)
  choose v hv dv using aux g⁻¹ hm' hi
  have vu (y : S) : v (u y) = y := by
    apply Subtype.ext
    have h := (a.move hm (hu y) (du y)).2
    have h' := (hi (u y).val).trans (u y).property
    have := dv (u y)
    exact T.unique (hv (u y)) ((T.symm _ _).trans (hu y))
      (show T.d (v (u y)).val (g⁻¹ • (u y).val) < T.d (u y).val (g⁻¹ • (u y).val) by omega)
      (by omega)
  have uv (y : S) : u (v y) = y := by
    apply Subtype.ext
    have h := (a.move hm' (hv y) (dv y)).2
    rw [inv_inv] at h
    have h' := (v y).property
    have := du (v y)
    exact T.unique (hu (v y)) ((T.symm _ _).trans (hv y))
      (show T.d (u (v y)).val (g • (v y).val) < T.d (v y).val (g • (v y).val) by omega)
      (by omega)
  let e : Equiv.Perm S := ⟨u, v, vu, uv⟩
  let p (i : ℤ) : S := (e ^ i) ⟨x, rfl⟩
  let f (i : ℤ) := (p i).val
  have nxt (i : ℤ) : p (i + 1) = u (p i) := by
    unfold p; rw [add_comm i, zpow_add, zpow_one]; rfl
  have adj (i : ℤ) : T.d (f i) (f (i + 1)) = 1 := by unfold f; rw [nxt]; exact hu _
  have nb (i : ℤ) : f i ≠ f (i + 2) := by
    intro h
    have he : u (p (i + 1)) = v (p (i + 1)) := by
      rw [← nxt, show i + 1 + 1 = i + 2 by omega, nxt i, vu]
      exact Subtype.ext h.symm
    have hb := dv (p (i + 1))
    rw [← he] at hb
    exact a.distinct hm (p (i + 1)).property (hu _) (du _) hb
  have line := T.line_of_steps adj nb
  refine ⟨f, k, line, by omega, fun i ↦ ?_⟩
  have path (n : ℕ) (hn : n ≤ k) : T.d (f (i + n)) (g • f i) + n = k := by
    induction n with
    | zero => simpa [f] using (p i).property
    | succ n ih =>
      specialize ih (by omega)
      let y := f (i + n)
      have hy : T.d y (g • y) = k := (p _).property
      have hy' : T.d y (g • f i) + n = k := ih
      have hh : T.d (g • f i) (g • y) = n := by
        rw [a.isometry]; unfold y; rw [line]; omega
      obtain ⟨w, hw, hw'⟩ := T.down (show y ≠ g • f i from fun h ↦ by
        have := T.zero.mpr h; omega)
      have hd := T.first (show T.d y (g • y) = T.d y (g • f i) + T.d (g • f i) (g • y)
        by omega) hw'
      have h : T.d (u (p (i + n))).val (g • y) + 1 = k := du _
      have eq := T.unique hw (hu (p (i + n))) hd (by omega)
      rw [Nat.cast_succ, ← add_assoc i]
      change T.d (p (i + ↑n + 1)).val (g • f i) + (n + 1) = k
      rw [nxt, ← eq]; omega
  have := path k le_rfl
  exact (T.zero.mp (show T.d (f (i + ↑k)) (g • f i) = 0 by omega)).symm

variable {f : ℤ → V}

omit a in
private lemma inj (hl : T.Line f) : Function.Injective f := by
  intro i j h
  have h' := T.zero.mpr h
  rw [hl] at h'
  omega

/-- Finite-order elements of a group acting without inversions on a nonempty discrete tree
fix a vertex. -/
public theorem fixed_of_finite [Nonempty V] (hg : IsOfFinOrder g) : ∃ x : V, g • x = x := by
  by_contra! h
  obtain ⟨f, k, hl, hk, hmove⟩ := a.exists_line h
  obtain ⟨n, hn, he⟩ := hg.exists_pow_eq_one
  have hpow (m : ℕ) : g ^ m • f 0 = f (m * k) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_smul, ih, hmove, Nat.cast_succ, add_mul, one_mul]
  specialize hpow n
  rw [he, one_smul] at hpow
  exact mul_ne_zero (by omega : (n : ℤ) ≠ 0) hk (inj hl hpow.symm)

-- The closest vertex on the line gives the two equal legs of the displacement path.
private lemma min_iff (hl : T.Line f) {k : ℤ} (hk : k ≠ 0)
    (ht : ∀ i, g • f i = f (i + k)) (y : V) :
    (∀ z : V, T.d y (g • y) ≤ T.d z (g • z)) ↔ ∃ i, f i = y := by
  have disp (z : V) : ∃ i, T.d z (g • z) = T.d (f i) z + k.natAbs + T.d (f i) z := by
    obtain ⟨i, hi⟩ := minimum (fun j ↦ T.d (f j) z)
    have adj (j : ℤ) : T.d (f j) (f (j + 1)) = 1 := by rw [hl]; omega
    have nb (j : ℤ) : f j ≠ f (j + 2) := fun e ↦ by have := inj hl e; omega
    have hr := T.along adj nb z i hi (i + k)
    have hs := T.along adj nb z i hi (i - k)
    have h₁ : T.d z (f (i + k)) = T.d z (f i) + T.d (f i) (f (i + k)) := by
      rw [T.symm z, T.symm z, hl]; omega
    have h₂ : T.d (f i) (g • z) = T.d (f i) (f (i + k)) + T.d (f (i + k)) (g • z) := by
      have h : g • f (i - k) = f i := by rw [ht, sub_add_cancel]
      have h' := a.isometry g (f (i - k)) z
      rw [h] at h'
      rw [hl, ← ht, a.isometry]; omega
    refine ⟨i, ?_⟩
    rw [T.join (fun e ↦ by have := inj hl e; omega) h₁ h₂, h₂, hl, ← ht, a.isometry, T.symm z]
    omega
  constructor
  · intro h
    obtain ⟨i, hi⟩ := disp y
    specialize h (f i)
    rw [ht, hl] at h
    exact ⟨i, T.zero.mp (by omega)⟩
  · rintro ⟨i, rfl⟩ z
    obtain ⟨j, hj⟩ := disp z
    rw [ht, hl]; omega

omit a in
private def translations (G : Type*) [Group G] [MulAction G V] (f : ℤ → V) : Subgroup G where
  carrier := {g | ∃ k : ℤ, ∀ i, g • f i = f (i + k)}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨l + k, fun i ↦ by rw [mul_smul, hl, hk, add_assoc]⟩
  inv_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨-k, fun i ↦ inv_smul_eq_iff.mpr (by rw [hk]; congr 1; omega)⟩

omit a in
private lemma faithful (hl : T.Line f)
    (hb : ∀ (g : G) (x y : V), g • x = x → g • y = y → 3 ≤ T.d x y → g = 1)
    (g : G) (h : ∀ i, g • f i = f i) : g = 1 :=
  hb _ _ _ (h 0) (h 3) (by rw [hl]; decide)

omit a in
private lemma cyclic (hl : T.Line f)
    (hb : ∀ (g : G) (x y : V), g • x = x → g • y = y → 3 ≤ T.d x y → g = 1) :
    IsCyclic (translations G f) := by
  choose k hk using fun g : translations G f ↦
    (show ∃ k : ℤ, ∀ i, g.val • f i = f (i + k) from g.property)
  let shift : translations G f →* Multiplicative ℤ := {
    toFun := fun g ↦ Multiplicative.ofAdd (k g)
    map_one' := by
      have h := hk 1 0
      rw [Subgroup.coe_one, one_smul, zero_add] at h
      exact congrArg Multiplicative.ofAdd (inj hl h.symm)
    map_mul' := by
      intro g h
      have he := hk (g * h) 0
      rw [Subgroup.coe_mul, mul_smul, hk, hk, zero_add, zero_add, add_comm (k h)] at he
      exact congrArg Multiplicative.ofAdd (inj hl he.symm) }
  apply isCyclic_of_injective shift
  intro g h he
  have e : k g = k h := congrArg Multiplicative.toAdd he
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  apply faithful hl hb
  intro i
  rw [mul_smul, inv_smul_eq_iff, hk, hk, e]

private lemma preserves (hl : T.Line f)
    (hb : ∀ (g : G) (x y : V), g • x = x → g • y = y → 3 ≤ T.d x y → g = 1)
    (hf : ∀ x : G, IsOfFinOrder x → x = 1) (s : G)
    (hs : ∀ i, ∃ j, f j = s • f i) : s ∈ translations G f := by
  choose u hu using hs
  have hu' (i j : ℤ) : (u i - u j).natAbs = (i - j).natAbs := by
    rw [← hl, ← hl, hu, hu, a.isometry]
  have h := hu' 1 0
  by_cases e : u 1 = u 0 + 1
  · refine ⟨u 0, fun i ↦ ?_⟩
    have h₀ := hu' i 0
    have h₁ := hu' i 1
    rw [← hu, show u i = i + u 0 by omega]
  · have rev (i : ℤ) : u i = u 0 - i := by
      have h₀ := hu' i 0
      have h₁ := hu' i 1
      omega
    have hsq : s ^ 2 = 1 := by
      apply faithful hl hb
      intro i
      rw [sq, mul_smul, ← hu, ← hu, rev, rev i, sub_sub_cancel]
    have es := hf s (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hsq⟩)
    rw [es]; exact Subgroup.one_mem _

/-- Suppose a torsion-free group acts without inversions on a nonempty discrete tree and
pointwise stabilizers of segments of length three or more are trivial. Every fixed-point-free
element lies in a malnormal cyclic subgroup. -/
public theorem exists_malnormal [Nonempty V]
    (hf : ∀ x : G, IsOfFinOrder x → x = 1)
    (hb : ∀ (g : G) (x y : V), g • x = x → g • y = y → 3 ≤ T.d x y → g = 1)
    (hg : ∀ x : V, g • x ≠ x) : ∃ C : Subgroup G, IsCyclic C ∧ Malnormal C ∧ g ∈ C := by
  obtain ⟨f, k, hl, _, ht⟩ := a.exists_line hg
  refine ⟨translations G f, cyclic hl hb, ?_, k, ht⟩
  rintro x ⟨m, hm⟩ hx s ⟨n, hn⟩
  have h₁ : m ≠ 0 := by
    rintro rfl; exact hx (faithful hl hb x (by simpa using hm))
  have h₂ : n ≠ 0 := by
    rintro rfl
    have h := faithful hl hb (s * x * s⁻¹) (by simpa using hn)
    exact hx ((MulAut.conj s).injective (h.trans (map_one _).symm))
  apply a.preserves hl hb hf s
  intro i
  apply (a.min_iff hl h₂ hn _).mp
  intro z
  obtain ⟨w, rfl⟩ := MulAction.bijective s |>.surjective z
  simp only [mul_smul, inv_smul_smul, a.isometry]
  exact (a.min_iff hl h₁ hm _).mpr ⟨i, rfl⟩ w

end Action
end TreeMetric
end MathlibExt.GroupTheory.ThreeClassesNoReal
