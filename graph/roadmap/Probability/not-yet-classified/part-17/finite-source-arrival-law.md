# A failure sees the repair queue with one fewer machine

Consider $N\ge1$ machines, failure rate $\lambda>0$ per working machine, and a single repairer
of rate $\mu>0$. Write $\pi_m$ for the stationary law of the number of failed machines with
population $m$ and $Z_m=\sum_{j=0}^m m! (\lambda/\mu)^j/(m-j)!$. The stationary failure flux
from state $i\lt N$ is $F_i=(N-i)\lambda\pi_N(i)$. Its total $\Lambda=\sum_{i\lt N}F_i$ is positive,
and the probability $F_i/\Lambda$ seen just before a failure is $\pi_{N-1}(i)$. In particular,
$\Lambda=\lambda(N-\mathbb E_{\pi_N}X)=\mu(1-\pi_N(0))=N\lambda Z_{N-1}/Z_N$.

## Sources

- O. J. Boxma, *Stochastic Performance Modelling* (2017), [§7.7, Remark 7.13, (7.13)–(7.14), and §7.8, arrival theorem and Remark 7.14, pp. 60–62](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf#page=60), for the repair model's equilibrium probabilities and the reduced-population sampling law. Boxma states the arrival theorem for closed product-form networks and gives the machine-repair equilibrium law; its single-repairer form and the three throughput expressions are not stated there and are proved here.
- S. S. Lavenberg and M. Reiser, *Stationary state probabilities at arrival instants for closed queueing networks with multiple types of customers*, [abstract, J. Appl. Probab. 17 (1980), 1048–1061](https://doi.org/10.2307/3213214), for the general arrival-epoch identity.
