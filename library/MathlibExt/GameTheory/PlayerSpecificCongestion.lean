/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CongestionGameSingleton
public import MathlibExt.GameTheory.OrdinalPotentialCycles
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Congestion games with player-specific costs

Each of finitely many players picks one resource, and player $i$ pays $c_i(r, k)$ on a resource $r$
used by $k$ players, nondecreasing in the load $k$. When all players have the same costs this is a
singleton congestion game, which has an exact potential, so every sequence of improving moves is
finite (`IsExactPotential.wellFounded_improvingMove`). With costs that depend on the player there
need be no potential. Does the game still have a pure equilibrium, and do players who keep improving
stop?

* `load`, `cost`: the number of players on a resource, and the cost of a player at the load of its
  resource.
* `isExactPotential_common`: with common costs the game is the singleton congestion game of
  `CongestionGameSingleton` and has its exact potential.
* `exists_isPureNash`: each player picking one resource, with costs nondecreasing in the load,
  there is a pure Nash equilibrium.
* `hasFIP_of_bool`: with two resources, every sequence of improving moves is finite.
* `favorite`, `favoriteCycle`, `favoriteCycle_bestReply`, `not_hasFIP_favorite`: three players and
  three resources, each player paying $0$ alone and $2$ shared on its favorite resource and $1$
  elsewhere, with a cycle of six best replies, so that not every sequence of improving moves is
  finite and there is no generalized ordinal potential.

**Reading.** Each player picking one resource, with costs nondecreasing in the load, a pure
equilibrium exists for every choice of player-specific costs. Players who improve one at a time stop
with two resources, and need not stop with three resources, even when every move is a best reply: in
the example, players chase their favorite resources around a cycle of six profiles. The example says
nothing about other games with three or more resources.

## References

* I. Milchtaich, *Congestion games with player-specific payoff functions*, Games and Economic
  Behavior 13 (1996), 111–124.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PlayerSpecificCongestion

open MathlibExt.GameTheory.PotentialGame Finset Relation

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]

/-- **Load of a resource.** For a finite set of players, a set $R$ of resources and a profile $s$ in
which every player picks one resource, the number of players $j$ with $s_j = r$.

Source: introduced here. -/
def load (s : ι → R) (r : R) : ℕ := (univ.filter fun j => s j = r).card

/-- **Player-specific cost.** For a finite set of players, costs $c_i(r, k)$ for player $i$ on the
resource $r$ used by $k$ players, and a profile $s$ in which every player picks one resource, the
cost $c_i(s_i, \ell)$ of player $i$, where $\ell$ is the load of its resource $s_i$, itself
included. When all players have the same costs $c_i = d$, this is the singleton congestion game with
delays $d$.

Source: in substance, I. Milchtaich, *Congestion games with player-specific payoff functions*, Games
and Economic Behavior 13 (1996), 111–124, stated there with payoffs nonincreasing in the number of
users. -/
def cost (c : ι → R → ℕ → ℝ) (i : ι) (s : ι → R) : ℝ := c i (s i) (load s (s i))

/-- **With common costs, each player picking one resource, the game has an exact potential.** For a
finite set of players, resources $R$ and delays $d(r, k)$, when every player $i$ pays
$c_i(r, k) = d(r, k)$, the cost of the game is that of the singleton congestion game with delays
$d$, and the potential of that congestion game is an exact potential: a unilateral move changes the
cost of the mover exactly as it changes the potential.

Source: derived here from the singleton congestion game. -/
theorem isExactPotential_common [Fintype R] (d : R → ℕ → ℝ) :
    cost (fun _ => d) = (CongestionGame.singleton (ι := ι) d).cost ∧
      IsExactPotential (cost (fun _ : ι => d)) (CongestionGame.singleton (ι := ι) d).potential := by
  have h : cost (fun _ : ι => d) = (CongestionGame.singleton (ι := ι) d).cost := by
    funext i s
    rw [CongestionGame.cost_singleton]
    rfl
  exact ⟨h, h ▸ CongestionGame.isExactPotential_potential _⟩

-- The number of players of `P` on `r`.
private def loadOn (P : Finset ι) (s : ι → R) (r : R) : ℕ := (P.filter fun j => s j = r).card

-- The load of the resource a player of `P` moves to.
omit [Fintype ι] in
private theorem loadOn_update_self {P : Finset ι} (s : ι → R) {i : ι} (hi : i ∈ P) {a : R}
    (ha : a ≠ s i) : loadOn P (Function.update s i a) a = loadOn P s a + 1 := by
  unfold loadOn
  have : (P.filter fun j => Function.update s i a j = a) =
      insert i (P.filter fun j => s j = a) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]
  rw [this, card_insert_of_notMem (by simp [Ne.symm ha])]

-- The load of the resource a player of `P` leaves.
omit [Fintype ι] in
private theorem loadOn_update_old {P : Finset ι} (s : ι → R) {i : ι} (hi : i ∈ P) {a : R}
    (ha : a ≠ s i) : loadOn P (Function.update s i a) (s i) + 1 = loadOn P s (s i) := by
  unfold loadOn
  have : (P.filter fun j => s j = s i) =
      insert i (P.filter fun j => Function.update s i a j = s i) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]
  rw [this, card_insert_of_notMem (by simp [ha])]

-- The loads of the other resources do not change.
omit [Fintype ι] in
private theorem loadOn_update_other (P : Finset ι) (s : ι → R) (i : ι) (a : R) {r : R}
    (hra : r ≠ a) (hrs : r ≠ s i) : loadOn P (Function.update s i a) r = loadOn P s r := by
  unfold loadOn
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp [Ne.symm hra, Ne.symm hrs]
  · simp [hj]

-- The loads after adding one player.
omit [Fintype ι] in
private theorem loadOn_insert {P : Finset ι} {a : ι} (ha : a ∉ P) (s : ι → R) (r : R) :
    loadOn (insert a P) s r = loadOn P s r + if s a = r then 1 else 0 := by
  unfold loadOn
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [ha])]
  · rfl

-- The loads depend only on the strategies of the players of `P`.
omit [Fintype ι] [DecidableEq ι] in
private theorem loadOn_congr {P : Finset ι} {s t : ι → R} (h : ∀ j ∈ P, s j = t j) (r : R) :
    loadOn P s r = loadOn P t r := by
  unfold loadOn
  congr 1
  exact filter_congr fun j hj => by rw [h j hj]

-- The load of the resource a player moves to.
private theorem load_update_self (s : ι → R) (i : ι) {a : R} (ha : a ≠ s i) :
    load (Function.update s i a) a = load s a + 1 :=
  loadOn_update_self s (mem_univ i) ha

-- The load of the resource a player leaves.
private theorem load_update_old (s : ι → R) (i : ι) {a : R} (ha : a ≠ s i) :
    load (Function.update s i a) (s i) + 1 = load s (s i) :=
  loadOn_update_old s (mem_univ i) ha

-- An equilibrium of the game played by the players of `P` alone.
private def IsEqOn (c : ι → R → ℕ → ℝ) (P : Finset ι) (s : ι → R) : Prop :=
  ∀ i ∈ P, ∀ r, r ≠ s i → c i (s i) (loadOn P s (s i)) ≤ c i r (loadOn P s r + 1)

-- One more player: the moves that follow its arrival end at an equilibrium.
omit [Fintype ι] in
private theorem isEqOn_insert [Finite R] [Nonempty R] (c : ι → R → ℕ → ℝ)
    (hc : ∀ i r, Monotone (c i r))
    {P : Finset ι} {a : ι} (ha : a ∉ P) {s : ι → R} (hs : IsEqOn c P s) :
    ∃ t, IsEqOn c (insert a P) t := by
  classical
  have := Fintype.ofFinite R
  set N : R → ℕ := loadOn P s with hN
  -- a best resource of each player for the loads `N` plus itself
  have best : ∀ i, ∃ r₀, ∀ r, c i r₀ (N r₀ + 1) ≤ c i r (N r + 1) := fun i => by
    obtain ⟨r₀, -, h⟩ := (univ : Finset R).exists_min_image (fun r => c i r (N r + 1))
      univ_nonempty
    exact ⟨r₀, fun r => h r (mem_univ r)⟩
  choose b hb using best
  -- the state: a profile, the resource with one extra player, and the players that moved
  let Inv : (ι → R) → R → Finset ι → Prop := fun τ h M =>
    (∀ r, loadOn (insert a P) τ r = N r + if r = h then 1 else 0) ∧
    (∀ i ∈ P, i ∉ M → τ i = s i) ∧
    (∀ i ∈ M, ∀ r, c i (τ i) (N (τ i) + 1) ≤ c i r (N r + 1)) ∧ a ∈ M
  -- at the end, an equilibrium
  have hend : ∀ τ h M, Inv τ h M →
      (∀ i ∈ P, i ∉ M → τ i = h → ∀ r, c i h (N h + 1) ≤ c i r (N r + 1)) →
      IsEqOn c (insert a P) τ := by
    rintro τ h M ⟨hl, hu, hm, haM⟩ hstop i hi r hr
    have hown : c i (τ i) (loadOn (insert a P) τ (τ i)) ≤ c i (τ i) (N (τ i) + 1) := by
      apply hc; rw [hl]; split_ifs <;> omega
    have halt : c i r (N r + 1) ≤ c i r (loadOn (insert a P) τ r + 1) := by
      apply hc; rw [hl]; omega
    by_cases hiM : i ∈ M
    · exact hown.trans ((hm i hiM r).trans halt)
    have hiP : i ∈ P := by
      rcases mem_insert.1 hi with rfl | h'
      · exact absurd haM hiM
      · exact h'
    by_cases hih : τ i = h
    · rw [hih] at hown ⊢
      exact hown.trans ((hstop i hiP hiM hih r).trans halt)
    · have h1 : loadOn (insert a P) τ (τ i) = N (τ i) := by rw [hl]; simp [hih]
      rw [h1, hu i hiP hiM]
      have := hs i hiP r (by rwa [← hu i hiP hiM])
      exact this.trans halt
  -- one move
  have hmove : ∀ τ h M, Inv τ h M → ∀ i ∈ P, i ∉ M → τ i = h →
      (∃ r, c i r (N r + 1) < c i h (N h + 1)) →
      Inv (Function.update τ i (b i)) (b i) (insert i M) := by
    rintro τ h M ⟨hl, hu, hm, haM⟩ i hiP hiM hih ⟨r', hr'⟩
    have hbh : b i ≠ h := by
      rintro hbh
      have := hb i r'
      rw [hbh] at this
      linarith
    have hiP' : i ∈ insert a P := mem_insert_of_mem hiP
    refine ⟨fun r => ?_, fun j hj hjM => ?_, fun j hj r => ?_, mem_insert_of_mem haM⟩
    · by_cases hr1 : r = b i
      · subst hr1
        rw [loadOn_update_self τ hiP' (by rwa [hih]), hl]
        simp [hbh]
      by_cases hr2 : r = h
      · rw [hr2]
        have := loadOn_update_old τ hiP' (a := b i) (by rwa [hih])
        rw [hih, hl] at this
        simp only [ite_true] at this
        simp only [Ne.symm hbh, ite_false]
        omega
      · rw [loadOn_update_other _ τ i (b i) hr1 (by rwa [hih]), hl]
        simp [hr1, hr2]
    · have hji : j ≠ i := fun e => hjM (e ▸ mem_insert_self i M)
      rw [Function.update_of_ne hji]
      exact hu j hj (fun h' => hjM (mem_insert_of_mem h'))
    · rcases mem_insert.1 hj with rfl | hj'
      · simp only [Function.update_self]
        exact hb j r
      · have hji : j ≠ i := fun e => hiM (e ▸ hj')
        rw [Function.update_of_ne hji]
        exact hm j hj' r
  -- iterate: each move adds a player to the moved ones
  have hiter : ∀ k τ h M, Inv τ h M → (P \ M).card = k → ∃ t, IsEqOn c (insert a P) t := by
    intro k
    induction k with
    | zero =>
      intro τ h M hinv hk
      refine ⟨τ, hend τ h M hinv fun i hi hiM _ r => ?_⟩
      have : i ∈ P \ M := mem_sdiff.2 ⟨hi, hiM⟩
      rw [card_eq_zero.1 hk] at this
      simp at this
    | succ k ih =>
      intro τ h M hinv hk
      by_cases hstop : ∀ i ∈ P, i ∉ M → τ i = h → ∀ r, c i h (N h + 1) ≤ c i r (N r + 1)
      · exact ⟨τ, hend τ h M hinv hstop⟩
      push Not at hstop
      obtain ⟨i, hiP, hiM, hih, r, hr⟩ := hstop
      refine ih _ _ _ (hmove τ h M hinv i hiP hiM hih ⟨r, hr⟩) ?_
      have : P \ insert i M = (P \ M).erase i := by
        ext j; simp [mem_sdiff, mem_erase]; tauto
      rw [this, card_erase_of_mem (mem_sdiff.2 ⟨hiP, hiM⟩), hk]
      rfl
  -- the arriving player takes a best resource
  refine hiter _ (Function.update s a (b a)) (b a) {a} ⟨fun r => ?_, fun i hi hiM => ?_,
    fun i hi r => ?_, mem_singleton_self a⟩ rfl
  · rw [loadOn_insert ha, Function.update_self,
      loadOn_congr (t := s) (fun j hj => Function.update_of_ne (by rintro rfl; exact ha hj) _ _)]
    simp only [hN]
    split_ifs <;> simp_all
  · exact Function.update_of_ne (by rintro rfl; exact hiM (mem_singleton_self _)) _ _
  · rw [mem_singleton.1 hi, Function.update_self]
    exact hb a r

/-- **Each player picking one resource, with costs nondecreasing in the load, there is a pure Nash
equilibrium.** Let $N$ be a finite set of players and $R$ a finite nonempty set of resources. Each
player picks one resource, and player $i$ pays $c_i(r, k)$ on a resource $r$ used by $k$ players,
where every $c_i(r, \cdot)$ is nondecreasing in the load $k$. Then some profile is a pure Nash
equilibrium: no player lowers its cost by moving to another resource. With no players every profile
is one.

Source: in substance, I. Milchtaich, *Congestion games with player-specific payoff functions*, Games
and Economic Behavior 13 (1996), 111–124, stated there with payoffs nonincreasing in the number of
users. -/
theorem exists_isPureNash [Finite R] [Nonempty R] (c : ι → R → ℕ → ℝ)
    (hc : ∀ i r, Monotone (c i r)) :
    ∃ s : ι → R, IsPureNash (cost c) s := by
  have key : ∀ P : Finset ι, ∃ s, IsEqOn c P s := by
    intro P
    induction P using Finset.induction_on with
    | empty => exact ⟨fun _ => Nonempty.some ‹_›, fun i hi => by simp at hi⟩
    | insert a P ha ih =>
      obtain ⟨s, hs⟩ := ih
      exact isEqOn_insert c hc ha hs
  obtain ⟨s, hs⟩ := key univ
  refine ⟨s, fun i a => ?_⟩
  by_cases ha : a = s i
  · subst ha; simp
  · have := hs i (mem_univ i) a ha
    simp only [cost, Function.update_self]
    rw [load_update_self s i ha]
    exact this

-- With two resources the loads add up to the number of players.
omit [DecidableEq ι] in
private theorem load_true_add_false (s : ι → Bool) :
    load s true + load s false = Fintype.card ι := by
  classical
  unfold load
  rw [← card_union_of_disjoint (disjoint_filter.2 fun j _ h h' => by simp_all)]
  congr 1
  ext j; cases s j <;> simp_all

-- An improving move changes the strategy of the mover.
private theorem ImprovingMove.ne (c : ι → R → ℕ → ℝ) {t s : ι → R}
    (h : ImprovingMove (cost c) t s) : ∃ i a, a ≠ s i ∧ t = Function.update s i a ∧
      c i a (load t a) < c i (s i) (load s (s i)) := by
  obtain ⟨i, a, rfl, hlt⟩ := h
  refine ⟨i, a, fun ha => ?_, rfl, by simpa [cost] using hlt⟩
  subst ha
  simp at hlt

/-- **Each player picking one of two resources, with costs nondecreasing in the load, every sequence
of improving moves is finite.** Let $N$ be a finite set of players and let each player pick one of
two resources, paying $c_i(r, k)$ on a resource $r$ used by $k$ players, where every
$c_i(r, \cdot)$ is nondecreasing. Then there is no infinite sequence of profiles in which each
profile arises from the previous one by a move of one player that strictly lowers its cost.

Source: in substance, I. Milchtaich, *Congestion games with player-specific payoff functions*, Games
and Economic Behavior 13 (1996), 111–124, stated there with payoffs nonincreasing in the number of
users. -/
theorem hasFIP_of_bool (c : ι → Bool → ℕ → ℝ) (hc : ∀ i r, Monotone (c i r)) :
    HasFIP (cost c) := by
  rintro ⟨f, hf⟩
  -- a profile repeats
  obtain ⟨a, b, hab, he⟩ : ∃ a b, a < b ∧ f a = f b := by
    obtain ⟨a, b, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, he⟩
    · exact ⟨b, a, h, he.symm⟩
  set p := b - a with hp
  have hp0 : 0 < p := by omega
  -- the periodic play
  set g : ℕ → ι → Bool := fun n => f (a + n % p) with hg
  have gper : ∀ n, g (n + p) = g n := by intro n; simp [hg, Nat.add_mod_right]
  have gmove : ∀ n, ImprovingMove (cost c) (g (n + 1)) (g n) := by
    intro n
    simp only [hg]
    by_cases hn : n % p + 1 < p
    · rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega), Nat.mod_eq_of_lt hn]
      exact hf (a + n % p)
    · have h1 : (n + 1) % p = 0 := by
        rw [Nat.add_mod]
        rcases Nat.lt_or_ge 1 p with hp1 | hp1
        · rw [Nat.one_mod_eq_one.2 (by omega)]
          have : n % p + 1 = p := by have := Nat.mod_lt n hp0; omega
          rw [this, Nat.mod_self]
        · have : p = 1 := by omega
          simp [this, Nat.mod_one]
      rw [h1, add_zero, he, show b = a + n % p + 1 by have := Nat.mod_lt n hp0; omega]
      exact hf (a + n % p)
  -- the loads of the two resources
  have hsum : ∀ n, load (g n) true + load (g n) false = Fintype.card ι :=
    fun n => load_true_add_false (g n)
  have gmod : ∀ n, g n = g (n % p) := fun n => by simp [hg]
  obtain ⟨m, hm, hmax⟩ := (range p).exists_max_image (fun n => load (g n) true)
    ⟨0, mem_range.2 hp0⟩
  set H := load (g m) true with hH
  have hle : ∀ n, load (g n) true ≤ H := fun n => by
    rw [gmod n]; exact hmax _ (mem_range.2 (Nat.mod_lt n hp0))
  -- the move into the largest load
  set n₀ := m + p - 1 with hn₀
  have hn₀1 : g (n₀ + 1) = g m := by rw [show n₀ + 1 = m + p by omega, gper]
  obtain ⟨j, x, hxj, hupd, hlt₀⟩ := ImprovingMove.ne c (gmove n₀)
  have hx : x = true := by
    by_contra hx
    have hx' : x = false := by simpa using hx
    subst hx'
    have h1 := load_update_old (g n₀) j hxj
    have hgj : g n₀ j = true := by cases h : g n₀ j <;> simp_all
    rw [← hupd, hgj, hn₀1] at h1
    have h2 : load (g n₀) true ≤ load (g m) true := hle n₀
    omega
  subst hx
  have hgj₀ : g n₀ j = false := by cases h : g n₀ j <;> simp_all
  have hgj₁ : g (n₀ + 1) j = true := by rw [hupd]; simp
  have hL₀ : load (g (n₀ + 1)) true = load (g n₀) true + 1 := by
    rw [hupd]; exact load_update_self _ _ hxj
  rw [hgj₀] at hlt₀
  -- the next move of the same player
  have hex : ∃ u, n₀ + 1 ≤ u ∧ g (u + 1) j = false :=
    ⟨n₀ + p + p - 1, by omega,
      by rw [show n₀ + p + p - 1 + 1 = n₀ + p + p by omega, gper, gper, hgj₀]⟩
  classical
  obtain ⟨u, ⟨hu1, hu2⟩, hmin⟩ : ∃ u, (n₀ + 1 ≤ u ∧ g (u + 1) j = false) ∧
      ∀ v < u, ¬ (n₀ + 1 ≤ v ∧ g (v + 1) j = false) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun v hv => Nat.find_min hex hv⟩
  have hgu : g u j = true := by
    rcases Nat.eq_or_lt_of_le hu1 with h | h
    · rw [← h, hgj₁]
    · have := hmin (u - 1) (by omega)
      simp only [not_and, show u - 1 + 1 = u by omega] at this
      simpa using this (by omega)
  obtain ⟨j', y, hyj, hupd', hlt₁⟩ := ImprovingMove.ne c (gmove u)
  have hj' : j' = j := by
    by_contra hne
    have := congrFun hupd' j
    rw [Function.update_of_ne (Ne.symm hne), hu2, hgu] at this
    exact absurd this (by simp)
  subst hj'
  have hy : y = false := by
    have := congrFun hupd' j'
    rw [Function.update_self, hu2] at this
    exact this.symm
  subst hy
  rw [hgu] at hlt₁
  have hF₁ : load (g (u + 1)) false = load (g u) false + 1 := by
    rw [hupd']; exact load_update_self _ _ hyj
  have e1 := hsum n₀
  have e2 := hsum (n₀ + 1)
  have e3 := hsum u
  have e4 := hsum (u + 1)
  have hLu := hle u
  have hHn : load (g (n₀ + 1)) true = H := by rw [hn₀1]
  have m1 : c j' true (load (g u) true) ≤ c j' true H := hc j' true hLu
  have m2 : c j' false (load (g n₀) false) ≤ c j' false (load (g (u + 1)) false) :=
    hc j' false (by omega)
  rw [hHn] at hlt₀
  linarith

/-- **Favorite resources.** For three players and three resources, numbered $0, 1, 2$, player $i$
pays $0$ on the resource $i$ when it is alone there, $2$ there when it shares it, and $1$ on each
other resource whatever its load.

Source: introduced here. -/
def favorite (i r : Fin 3) (k : ℕ) : ℝ := ((if r = i then (if k ≤ 1 then 0 else 2) else 1 : ℕ) : ℝ)

/-- **The costs with favorite resources are nondecreasing in the load.** For three players and three
resources, where player $i$ pays $0$ alone and $2$ shared on the resource $i$ and $1$ on each other
resource, the cost of each player on each resource is nondecreasing in the number of players there.

Source: derived here. -/
theorem favorite_monotone (i r : Fin 3) : Monotone (favorite i r) := by
  intro k l hkl
  unfold favorite
  split_ifs <;> first | omega | norm_num

/-- **A cycle of six profiles.** For three players with three resources, the profiles $(0, 0, 1)$,
$(0, 0, 2)$, $(2, 0, 2)$, $(2, 1, 2)$, $(2, 1, 1)$, $(0, 1, 1)$, where the $i$-th entry is the
resource of player $i$.

Source: introduced here. -/
def favoriteCycle : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 0, 1], ![0, 0, 2], ![2, 0, 2], ![2, 1, 2], ![2, 1, 1], ![0, 1, 1]]

/-- **With favorite resources, each player picking one resource, the six profiles $(0, 0, 1)$,
$(0, 0, 2)$, $(2, 0, 2)$, $(2, 1, 2)$, $(2, 1, 1)$, $(0, 1, 1)$ form a cycle of best replies.** For
three players and three resources, where player $i$ pays $0$ alone and $2$ shared on the resource
$i$ and $1$ on each other resource, each profile of the cycle, the last followed by the first,
arises from the previous one by a move of one player that strictly lowers its cost and that no other
resource beats.

Source: derived here. -/
theorem favoriteCycle_bestReply (k : Fin 6) : ∃ i a,
    favoriteCycle (k + 1) = Function.update (favoriteCycle k) i a ∧
    cost favorite i (favoriteCycle (k + 1)) < cost favorite i (favoriteCycle k) ∧
    ∀ r, cost favorite i (favoriteCycle (k + 1)) ≤
      cost favorite i (Function.update (favoriteCycle k) i r) := by
  simp only [cost, favorite, Nat.cast_lt, Nat.cast_le]
  fin_cases k <;> decide

/-- **With favorite resources, each player picking one resource, not every sequence of improving
moves is finite, and the game has no generalized ordinal potential.** For three players and three
resources, where player $i$ pays $0$ alone and $2$ shared on the resource $i$ and $1$ on each other
resource, costs that are nondecreasing in the load, there is an infinite sequence of improving
moves, and no real function on the profiles strictly decreases along every improving move.

Source: derived here; in substance, the failure of the finite improvement property with
player-specific costs is in I. Milchtaich, *Congestion games with player-specific payoff functions*,
Games and Economic Behavior 13 (1996), 111–124, with another example. -/
theorem not_hasFIP_favorite : ¬ HasFIP (cost favorite) ∧
    ¬ ∃ Φ : (Fin 3 → Fin 3) → ℝ, IsGeneralizedOrdinalPotential (cost favorite) Φ := by
  have hm : ∀ k, ImprovingMove (cost favorite) (favoriteCycle (k + 1)) (favoriteCycle k) := by
    intro k
    obtain ⟨i, a, he, hlt, -⟩ := favoriteCycle_bestReply k
    exact ⟨i, a, he, hlt⟩
  have hnot : ¬ HasFIP (cost favorite) := by
    apply not_hasFIP_of_improvementCycle (s := favoriteCycle 0)
    exact .head (hm 5) (.head (hm 4) (.head (hm 3) (.head (hm 2) (.head (hm 1) (.single (hm 0))))))
  exact ⟨hnot, fun ⟨Φ, hΦ⟩ => hnot (hasFIP_of_isGeneralizedOrdinalPotential hΦ)⟩

end MathlibExt.GameTheory.PlayerSpecificCongestion
