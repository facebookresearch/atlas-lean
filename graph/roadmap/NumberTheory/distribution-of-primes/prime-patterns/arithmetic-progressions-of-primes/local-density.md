# Local Density

Local divisibility density on `(ZMod D)^t` where `D = lcm_{k} d k`.
For `d : Fin m × Bool → ℕ` with `∀ k, 1 ≤ d k` (so `D ≥ 1`), this is the fraction of
`x : Fin t → Fin D` satisfying `∀ k, (d k : ℤ) ∣ thetaForm W L b k.1 (fun r => (x r : ℤ))`.
