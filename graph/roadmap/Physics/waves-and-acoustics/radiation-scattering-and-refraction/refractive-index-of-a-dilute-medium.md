# Refractive index of a dilute medium of bound charges

In the dilute-medium model, $N$ bound charges per unit volume, each a damped oscillator of frequency $\omega_0$ and damping rate $\gamma$, give the complex refractive index $n(\omega) = 1+\frac{Nq^2}{2\varepsilon_0m}\,\frac{1}{\omega_0^2-\omega^2+i\gamma\omega}$, valid while $|n-1|\ll1$.

**Definition.** With fields proportional to $e^{i\omega t}$, a finite family of species $j$ of number density $N_j\ge0$, charge $q_j$, mass $m_j>0$, resonance $\omega_j\ge0$ and damping $\gamma_j\ge0$, and for $\omega>0$ with $\omega\ne\omega_j$ for every $j$ with $\gamma_j = 0$ (away from undamped resonances), the dilute-medium index is

$$n(\omega) = 1 + \sum_j\frac{N_jq_j^2}{2\varepsilon_0m_j}\,\frac{1}{\omega_j^2-\omega^2+i\gamma_j\omega}.$$

**Properties.** Write $n = n' - in''$. Then $n'' = \sum_j\frac{N_jq_j^2}{2\varepsilon_0m_j}\frac{\gamma_j\omega}{(\omega_j^2-\omega^2)^2+\gamma_j^2\omega^2}\ge0$, and for $c>0$ and $n'\ne0$, a plane wave $e^{i\omega(t-nz/c)}$ has phase speed $c/n'$ and intensity decaying as $e^{-2\omega n''z/c}$. For $\gamma_j = 0$, $\omega$ below every $\omega_j$ and some $N_jq_j\ne0$, $n'>1$ and $dn'/d\omega>0$ (normal dispersion). For free charges ($\omega_j = \gamma_j = 0$) $n = 1-\omega_p^2/(2\omega^2)$ with $\omega_p^2 = \sum_jN_jq_j^2/(\varepsilon_0m_j)$, the first-order form of $n^2 = 1-\omega_p^2/\omega^2$.

## Expansion

For $c>0$, the model wave has phase $\omega(t-n'z/c)$ and relative intensity $\exp(-2\omega n''z/c)$. An undamped species contributes zero to $n''$ away from resonance.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 30-7: [Chapter 30](https://www.feynmanlectures.caltech.edu/I_30.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 31-1 to 31-5: [Chapter 31](https://www.feynmanlectures.caltech.edu/I_31.html).
