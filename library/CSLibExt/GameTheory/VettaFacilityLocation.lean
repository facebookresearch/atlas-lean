/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.UtilityGame

/-!
# Vetta's competitive facility location game

Providers choose locations from finite sets. Each client has a reservation value and a connection
cost to every location, at most that value, and buys from a cheapest provider at a second price:
the cheapest connection cost of the other providers, capped at the reservation value. The
providers' profits are their payoffs, and the clients' total surplus is the social value.

## Main definitions

* `CompetitiveFacilityLocation`: the providers' location sets, the clients' reservation values
  and their connection costs, each cost at most the reservation value.
* `CompetitiveFacilityLocation.cappedCost`, `CompetitiveFacilityLocation.socialValue`: the
  cheapest connection cost from a set of locations, capped at the reservation value, and the
  clients' total surplus.
* `CompetitiveFacilityLocation.IsCheapest`, `CompetitiveFacilityLocation.price`,
  `CompetitiveFacilityLocation.profit`: who serves a client, at what price, and with what profit.
* `CompetitiveFacilityLocation.game`: the utility game.

## Implementation notes

This definition reads ties literally: when several providers have the cheapest connection cost of
a client (for instance, providers at one location), every one of them counts as a cheapest
provider and its price is computed from the other providers' costs, so it equals that common
cost and none of them earns anything from the client.

## References

* E. Tardos and T. Wexler, "Network Formation Games and the Potential Function Method", in
  *Algorithmic Game Theory*, Cambridge University Press, 2007 (not read; unverified)
* A. Vetta, "Nash Equilibria in Competitive Societies, with Applications to Facility Location,
  Traffic Routing and Auctions", 43rd Annual IEEE Symposium on Foundations of Computer Science
  (FOCS 2002), 2002 (not read; unverified)
-/

@[expose] public section

namespace Cslib.GameTheory

open Finset

-- The data of a competitive facility location game with providers `ι`, locations `L` and
-- clients `J`: each provider's finite nonempty set of locations, each client's reservation value
-- and its connection cost to each location, which is at most the reservation value. The docstring
-- of `CompetitiveFacilityLocation.game` states them.
structure CompetitiveFacilityLocation (ι L J : Type*) where
  /-- The locations provider `i` may choose from. -/
  locations : ι → Finset L
  /-- Every provider has a location to choose. -/
  locations_nonempty : ∀ i, (locations i).Nonempty
  /-- The reservation value of client `j`. -/
  reservation : J → ℝ
  /-- The connection cost of client `j` to location `ℓ`. -/
  cost : J → L → ℝ
  /-- No connection cost exceeds the client's reservation value. -/
  cost_le_reservation : ∀ j ℓ, cost j ℓ ≤ reservation j

namespace CompetitiveFacilityLocation

variable {ι L J : Type*} (F : CompetitiveFacilityLocation ι L J)

-- The capped cost `min (π j) (min over ℓ ∈ X of c j ℓ)` of client `j` for a set `X` of
-- locations: its cheapest connection cost to `X`, capped at its reservation value, which is the
-- reservation value when `X` is empty.
def cappedCost (X : Finset L) (j : J) : ℝ :=
  X.fold min (F.reservation j) (F.cost j)

-- The social value of a set `X` of opened locations: the clients' total surplus, the sum over
-- clients of the reservation value minus the capped cost.
def socialValue [Fintype J] (X : Finset L) : ℝ :=
  ∑ j, (F.reservation j - F.cappedCost X j)

variable [Fintype ι] [DecidableEq ι] [DecidableEq L]

-- Provider `i` is a cheapest provider of client `j` at the profile `s`: no provider has a
-- smaller connection cost to `j`.
def IsCheapest (s : ∀ i, {ℓ : L // ℓ ∈ F.locations i}) (j : J) (i : ι) : Prop :=
  ∀ k, F.cost j (s i) ≤ F.cost j (s k)

-- The price for provider `i` and client `j` at the profile `s`: the cheapest connection cost of
-- the other providers, capped at the reservation value, which is the reservation value if there
-- is no other provider. Client `j` pays it to `i` when `i` is a cheapest provider of `j`; it is
-- then the second-cheapest connection cost, capped at the reservation value.
def price (s : ∀ i, {ℓ : L // ℓ ∈ F.locations i}) (j : J) (i : ι) : ℝ :=
  F.cappedCost ((univ.erase i).image fun k => (s k).val) j

-- The profit provider `i` earns from client `j` at the profile `s`: the price minus its own
-- connection cost when it is a cheapest provider of `j`, and zero otherwise.
noncomputable def profit (s : ∀ i, {ℓ : L // ℓ ∈ F.locations i}) (i : ι) (j : J) : ℝ := by
  classical
  exact if F.IsCheapest s j i then F.price s j i - F.cost j (s i) else 0

/-- **Vetta's competitive facility location game.** Providers `i` choose locations from their
finite nonempty sets `F.locations i`. Client `j` has reservation value $\pi_j$ and connection
costs $c_j(\ell) \le \pi_j$ to the locations $\ell$. At a profile $s$, a provider with no
provider of smaller connection cost is a cheapest provider of `j` (`IsCheapest`). It is paid the
price $\min(\pi_j, \min_{k \ne i} c_j(s_k))$, the cheapest connection cost of the other providers
capped at $\pi_j$, which is $\pi_j$ if there is no other provider (`price`). It earns from `j`
that price minus its own connection cost; every other provider earns nothing from `j`
(`profit`). A provider's payoff is the sum of its earnings over the clients. The social value of
a set $X$ of opened locations is $\sum_j (\pi_j - \min(\pi_j, \min_{\ell \in X} c_j(\ell)))$
(`socialValue`), so the social welfare of a profile is
$\sum_j (\pi_j - \min(\pi_j, \min_i c_j(s_i)))$.

This definition reads ties literally: when several providers have the cheapest connection cost
of `j` (for instance, providers at one location), each of them is a cheapest provider and its
price equals its own cost, so none of them earns anything from `j`; the choice among them does
not affect any payoff.

Source: E. Tardos and T. Wexler, "Network Formation Games and the Potential Function Method",
in *Algorithmic Game Theory*, Cambridge University Press, 2007 (not read; unverified).

Source: A. Vetta, "Nash Equilibria in Competitive Societies, with Applications to Facility
Location, Traffic Routing and Auctions", 43rd Annual IEEE Symposium on Foundations of Computer
Science (FOCS 2002), 2002 (not read; unverified). -/
noncomputable def game [Fintype J] : UtilityGame ι L where
  actions := F.locations
  toStrategicGame :=
    { payoff := fun i s => ∑ j, F.profit s i j
      strategy_nonempty := fun i => (F.locations_nonempty i).to_subtype }
  socialValue := F.socialValue

end CompetitiveFacilityLocation

-- The data and the building blocks of the game are documented by the docstring of
-- `CompetitiveFacilityLocation.game`, which states each of them.
attribute [nolint docBlame] CompetitiveFacilityLocation CompetitiveFacilityLocation.cappedCost
  CompetitiveFacilityLocation.socialValue CompetitiveFacilityLocation.IsCheapest
  CompetitiveFacilityLocation.price CompetitiveFacilityLocation.profit

end Cslib.GameTheory
