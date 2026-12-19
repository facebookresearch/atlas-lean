# Ideal soliton degrees give one expected release in the LT peeling recurrence

With $m\ge1$ input packets left, the ideal soliton law assigns probability $1/m$ to degree
one and $1/[d(d-1)]$ to each integer degree $2\le d\le m$. The probabilities sum to one
and the mean degree equals $H_m=\sum_{j=1}^m 1/j$. In the mean-count peeling recurrence a
check of degree $d$ loses a neighbor with probability $d/m$. Starting with $m$ times the
degree law, the expected influx from degree two to degree one is one whenever $m\ge2$.
For every higher degree still possible after this step, the count retained at that degree
plus the influx from the next degree is exactly the ideal count for $m-1$ packets. In the
natural-number indexing below, subtraction denotes $\max\{m-1,0\}$.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). For the specified degree law and mean-count update, normalization, the harmonic-number formula for the expected degree and the one-release recurrence are proved here. The statement and proof here are this formalization’s own.
