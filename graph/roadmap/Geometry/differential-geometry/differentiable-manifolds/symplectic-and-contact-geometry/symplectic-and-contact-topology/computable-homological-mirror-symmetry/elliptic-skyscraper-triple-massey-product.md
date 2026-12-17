# A triple Massey product between skyscraper sheaves on an elliptic curve

Let $\operatorname{Im}\tau>0$, $\Lambda=\mathbb Z+\tau\mathbb Z$, $E=\mathbb C/\Lambda$, and $\xi=(1+\tau)/2$. Write $[w]$ for the class of $w\in\mathbb C$ and $t_w$ for translation by $[w]$. Use $\theta(z;\tau)=\sum_{k\in\mathbb Z}\exp(2\pi i(\tau k^2/2+kz))$. Let $L$ be the line bundle obtained from $\mathbb C\times\mathbb C$ by the identifications $(z,v)\sim(z+1,v)$ and $(z,v)\sim(z+\tau,\exp(-\pi i\tau-2\pi i z)v)$. For $x,y\in\mathbb C\setminus\Lambda$, put $P=t_y^*L\otimes L^{-1}$ and $M=t_{y+\xi}^*L$. Write $k_p$ for the skyscraper sheaf with fiber $\mathbb C$ at $p\in E$ and zero stalks elsewhere, on which functions act by evaluation at $p$. Use the fiber coordinates induced by the given trivialization on $\mathbb C$, using $z+w$ as the lift for $t_w^*L$.

Let $\epsilon:k_{[0]}\to P[1]$ be the connecting morphism of the extension $0\to P\to M\to k_{[0]}\to 0$, where the injection is multiplication by $\theta(z+\xi;\tau)$ and the quotient is evaluation at the lift $0$. Here $[1]$ on a sheaf denotes the cohomological shift that puts it in degree $-1$. Let $f_0:\mathcal O_E\to k_{[0]}$, $g_x:P\to k_{[x]}$, and $f_x:\mathcal O_E\to k_{[x]}$ be the evaluation maps, using the lift $x$ for $g_x$. Use the Massey-product sign convention in which one composes a lift of $f_0$ to $M$ with an extension of $g_x$ across $P\to M$. Then the triple Massey product of $f_0,\epsilon,g_x[1]$ is the singleton in $\operatorname{Hom}(\mathcal O_E,k_{[x]})$ whose element is

$$
\frac{\theta(x+y+\xi;\tau)}{\theta(y+\xi;\tau)\,\theta(x+\xi;\tau)}\,f_x.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Polishchuk, "Massey and Fukaya products on elliptic curves", Advances in Theoretical and Mathematical Physics 4 (2000), 1187–1207, doi:10.4310/atmp.2000.v4.n6.a1, §1.2, Proposition 1.2 and its proof, pp. 1190–1191.
