# Score

`score hn D X Y = Real.sign (P - N) * (max P N / n)` with `P = peak hn D X Y` and
`N = peak hn D (-X) Y`: the sign of the difference of the positive and negative peaks times
their larger value divided by the sample length. A tie gives zero, not either peak divided by
`n`. This is the local similarity score of Ruan et al. (2006).
