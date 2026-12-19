# Refractive index of a dilute medium of bound charges

In the dilute-medium model, $N$ bound charges per unit volume, each a damped oscillator of frequency $\omega_0$ and damping rate $\gamma$, give the complex refractive index $n(\omega) = 1+\frac{Nq^2}{2\varepsilon_0m}\,\frac{1}{\omega_0^2-\omega^2+i\gamma\omega}$.

**Definition.** With fields proportional to $e^{i\omega t}$ and vacuum permittivity $\varepsilon_0>0$, a finite family of species $j$ of number density $N_j\ge0$, charge $q_j$, mass $m_j>0$, resonance $\omega_j\ge0$ and damping $\gamma_j\ge0$, and for $\omega>0$ with $\omega\ne\omega_j$ for every $j$ with $\gamma_j = 0$ (away from undamped resonances), the dilute-medium index is

$$n(\omega) = 1 + \sum_j\frac{N_jq_j^2}{2\varepsilon_0m_j}\,\frac{1}{\omega_j^2-\omega^2+i\gamma_j\omega}.$$

**Properties.** Write $n = n' - in''$. Then $n'' = \sum_j\frac{N_jq_j^2}{2\varepsilon_0m_j}\frac{\gamma_j\omega}{(\omega_j^2-\omega^2)^2+\gamma_j^2\omega^2}\ge0$, and for $c>0$, a plane wave $e^{i\omega(t-nz/c)}$ equals $e^{-\omega n''z/c}e^{i\omega(t-n'z/c)}$ with intensity exactly $e^{-2\omega n''z/c}$ for all $t, z$, at most $1$ for $z \ge 0$; if moreover $n'\ne0$, $c/n'$ is the unique velocity $v$ with $\omega(t+s-n'(z+vs)/c) = \omega(t-n'z/c)$ for all $t, z, s$. For $\gamma_j = 0$, $\omega$ below every $\omega_j$ and some $N_jq_j\ne0$, $n'>1$ and $dn'/d\omega>0$. For free charges ($\omega_j = \gamma_j = 0$) $n = 1-\omega_p^2/(2\omega^2)$ with $\omega_p^2 = \sum_jN_jq_j^2/(\varepsilon_0m_j)$, and $n^2 = 1-\omega_p^2/\omega^2+(\omega_p^2/(2\omega^2))^2$ exactly; scaling every density by $\delta$, $(1+\delta(n-1))^2-(1-\delta\omega_p^2/\omega^2) = O(\delta^2)$ as $\delta \to 0$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 30-7: [Chapter 30](https://www.feynmanlectures.caltech.edu/I_30.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 31-1 to 31-5: [Chapter 31](https://www.feynmanlectures.caltech.edu/I_31.html).
