# Regular random restrictions

For an integer $n\ge 1$, let $[n]=\{1,\ldots,n\}$. A restriction is a map $\rho:[n]\to\{0,1,*\}$: a bit fixes the coordinate and a star leaves it free. Write $V=\rho^{-1}(*)$. For $f:\{0,1\}^n\to\{0,1\}$, the restricted function $f|_\rho$ maps an assignment on $V$ to the value of $f$ after filling the stars with that assignment. For $p\in[0,1]$, a probability distribution on restrictions is $p$-regular if $\Pr[\rho(i)=*]=p$ for every $i\in[n]$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Shuichi Hirahara and Rahul Santhanam, "On the Average-Case Complexity of MCSP and Its Variants", Computational Complexity Conference (CCC), 2017, doi:10.4230/LIPIcs.CCC.2017.7, Section 4, paragraph following Theorem 26, p. 7:11.
