# Opposite pulses sum

For two opposite pulses, each with rest-frame energy `L / 2`, let `φ` be the emission
angle of one pulse to the relative-motion axis, with signed observer speed `v` along that axis.
Their transformed energies are
`Pminus = (L / 2) * LorentzGroup.γ (v / c) * (1 - v * Real.cos φ / c)` and
`Pplus = (L / 2) * LorentzGroup.γ (v / c) * (1 + v * Real.cos φ / c)`.
Then `Pminus + Pplus = L * LorentzGroup.γ (v / c)` because the opposite cosine terms cancel,
as in the source's balance of the two transformed pulse energies.

The real identity holds for all inputs. For `c > 0` and `|v| ≥ c`, the totalized factor
`LorentzGroup.γ (v / c)` is `0`; at `c = 0`, Lean's `v / c = 0` gives factor `1`.
These are arithmetic values outside the physical domain. Radiation interpretation requires
`c > 0` and `|v| < c`.
