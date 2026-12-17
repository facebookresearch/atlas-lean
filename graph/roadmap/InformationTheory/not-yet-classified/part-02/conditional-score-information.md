# Row normalization strengthens a variational bound on mutual information

Let $p$ be a strictly positive finite input law, $W$ a strictly positive finite channel and
$q=pW$ its output law. For a real score $g(x,y)$ put $Z_x=E_q e^{g(x,Y)}$ and $Z=E_pZ_X$.
Then $E_{pW}g-\log Z\le E_{pW}g-E_p\log Z_X\le I(X;Y)$ in nats. The first inequality is
an equality precisely for constant row normalizers. The second is an equality precisely
when tilting $q$ separately by each score row gives that channel row. In particular the score
$\log(W(y\mid x)/q_y)$ attains the upper bound. Both alphabets are finite and nonempty.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §4.7, (4.26)–(4.27), p. 82, gives the global and row-normalized bounds. The proof of Theorem 4.6, p. 72, identifies the divergence to the tilted law. Here the two equality conditions are proved for positive finite laws: constant row normalizers for the first bound and exact recovery of each channel row for the second. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
