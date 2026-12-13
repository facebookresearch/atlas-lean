# The generating functional of the arrival times

**The generating functional of the arrival times** (Karlin–Taylor 1975, ch. 4). Let `T` be
i.i.d. exponential interarrival times of rate `r > 0`, with arrival times
`S j = arrivalTime T j` and counting process `N = count T`. For continuous `g ≥ 0`, `t ≥ 0` and
`n : ℕ`, `E[1{N t = n} ∏_{j = 1}^{n} g (S j)] = e^{-r t} r^n (∫_0^t g)^n / n!`. With `g = 1`
this is the Poisson law of `N t`. For `t > 0` the right side is `P(N t = n) (t⁻¹ ∫_0^t g)^n`, its
value when, given `N t = n`, the arrival times are the order statistics of `n` independent uniform
points of `[0, t]`.
