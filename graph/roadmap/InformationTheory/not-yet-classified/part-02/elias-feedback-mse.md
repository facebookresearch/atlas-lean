# Elias feedback sends the residual at constant power

Model centered signals in a real
inner product space, with squared norm giving mean-square energy. Let $r_n$ be the residual
before transmission $n+1$, initially nonzero; let noise $z_n$ be orthogonal to $r_n$ and have
energy $v>0$. At power $P>0$ the sender transmits $x_n=\sqrt P\,r_n/\|r_n\|$. Given
$y_n=x_n+z_n$, the receiver adds $a_n y_n$ to its estimate, with
$a_n=\|r_n\|\sqrt P/(P+v)$. Every transmission then has energy $P$, the updated residual is
orthogonal to $y_n$, and after $n$ uses its energy is $\|r_0\|^2(v/(P+v))^n$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §23.3.3, pp. 457–459, gives Elias’ Gaussian feedback scheme (Fig. 23.5) and the residual variance in terms of capacity. The last fraction on p. 459 prints signal power in the numerator. This formalization derives the noise-power factor $v/(P+v)$ from the orthogonal projection update, without a Gaussian assumption. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
