# Without-replacement bounds for uniform random injections

Let $T, \alpha$ be finite sets with $|T| \le |\alpha|$, and let $e$ be a uniformly random injection $T \hookrightarrow \alpha$. For every subset $Q \subseteq \alpha$,

$$
\Pr[e(i) \in Q \text{ for all } i \in T] \le \Bigl(\frac{|Q|}{|\alpha|}\Bigr)^{|T|}
$$

(negative correlation of without-replacement draws; Bender, Farach-Colton, Kuszmaul, Kuszmaul and Liu, Section 5.3). If $T$ is empty, both sides are $1$.

## Proof sketch

The without-replacement probability is $\prod_{k<|T|}\frac{|Q|-k}{|\alpha|-k} \le (|Q|/|\alpha|)^{|T|}$, since $(|Q|-k)/(|\alpha|-k) \le |Q|/|\alpha|$ whenever $|Q| \le |\alpha|$.

## Sources

- M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul and M. Liu, "On the Optimal Time/Space Tradeoff for Hash Tables", Proceedings of the 54th Annual ACM Symposium on Theory of Computing (STOC), 2022; full version arXiv:2111.00602v2, Section 5.3, p. 35.
- Y. Arbitman, M. Naor and G. Segev, "Backyard Cuckoo Hashing: Constant Worst-Case Operations with a Succinct Representation", Proceedings of the 51st Annual IEEE Symposium on Foundations of Computer Science (FOCS), 2010.
