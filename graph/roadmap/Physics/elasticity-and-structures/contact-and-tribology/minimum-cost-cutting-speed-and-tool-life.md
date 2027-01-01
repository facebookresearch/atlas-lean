# Minimum-cost cutting speed and tool life

For a fixed cut, let the machining time at speed $v>0$ be $\lambda/v$. Take real parameters
$\lambda,C>0$ and $0<n<1$. Let $c_0>0$ be the machine and labour cost per unit time, $t_c\ge 0$
the time to change the tool and $c_t\ge 0$ the tool cost per change. At least one of $t_c,c_t$
must be positive. Model tool life $T$ and cost per part $c$ by

$$T(v)=\left(\frac{C}{v}\right)^{1/n},\qquad
c(v)=c_0\frac{\lambda}{v}+(c_0t_c+c_t)\frac{\lambda/v}{T(v)}.$$

For every $v>0$, the life is positive and satisfies Taylor's law $vT(v)^n=C$. Set

$$T_{\ast} = \left(\frac1n-1\right)\left(t_c+\frac{c_t}{c_0}\right),\qquad
v_{\ast} = \frac{C}{T_{\ast}^n}.$$

Both are positive. At speed $v_{\ast}$ the tool life is $T(v_{\ast})=T_{\ast}$ and the cost
per part is minimal: $c(v_{\ast})\le c(v)$ for every $v>0$.

## Sources

- Y. Koren, [*The Optimal Locus Approach With Machining Applications*](https://ykoren.engin.umich.edu/wp-content/uploads/sites/122/2014/05/74.-The-Optimal-Locus-Approach-with-Machining-Applications.pdf),
  *Journal of Dynamic Systems, Measurement, and Control* 111 (1989), §2, pp. 260–261, Eqs. (1)–(6).
  In (1) take the turning time with fixed workpiece diameter $D$, length $L$ and feed $f$,
  writing $\lambda=\pi D L/f$. In the tool law (5) and minimum-cost speed (6), Koren's exponent
  on speed corresponds to $1/n$ here and the constant to $C^{1/n}$. The model here optimizes
  over all positive speeds, not just the limited range over which Koren describes the law as an
  approximation.
- Purdue University, [*Formulas for the Final Exam of ME363*](https://engineering.purdue.edu/ME363/public-web/announcements_files/exam2_24_equation%20sheet.pdf),
  Fall 2024, PDF p. 2, for Taylor's law and the minimum-cost tool life. Only the first three cost
  terms are included here, not handling.
- Historical reference: F. W. Taylor, *On the art of cutting metals*, *Transactions of the American Society of Mechanical Engineers* 28 (1907), pp. 31–350 (not read; unverified).
