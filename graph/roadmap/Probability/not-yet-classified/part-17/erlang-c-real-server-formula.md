# The Erlang C formula for real server counts

For offered load $a>0$ and real staffing $s>a$, put
$C(s,a)=(\int_0^\infty at(1+t)^{s-1}e^{-at}\,dt)^{-1}$. At an integer $n>a$ it is the Erlang C
value $u/(\sum_{j=0}^{n-1}a^j/j!+u)$, where $u=a^n/(n!(1-a/n))$. For fixed $a$ it decreases
strictly as $s$ increases. For each $\beta>0$, $C(a+\beta\sqrt a,a)$ converges as $a\to\infty$
to $(1+\beta\Phi(\beta)/\varphi(\beta))^{-1}$, using the standard normal CDF and density.

## Sources

- A. J. E. M. Janssen, J. S. H. van Leeuwaarden and B. Zwart, *Refining Square Root Staffing by Expanding Erlang C*, [§2, (2.1), (2.5), and Theorem 3](https://nuhagphp.univie.ac.at/janssen/data/p166.pdf#page=3), for the continuation to real staffing and the square-root staffing limit.
- I. Adan and J. Resing, *Queueing Systems* (2015), [§5.1, (5.1), p. 44](https://www.win.tue.nl/~iadan/queueing.pdf#page=44), for the integer-server delay probability.
- Strict decrease in $s$ at fixed $a$ is derived here: the integrand increases strictly in $s$ for $t>0$.
