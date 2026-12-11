# Clinical decision making: from a two-way table to a choice

A signal is correct three times out of four. Should its positive result change your action, even if state 0 is still more likely? Work the table before you answer. All counts and preferences in this course are invented. A and B are abstract actions, not recommendations for anyone.

**Entry:** elementary probability, fractions and linear equations. **Exit:** build a joint table from a prior and two likelihoods; condition on the right denominator; translate a loss table into a threshold including the tie; roll back a tree and explain why accuracy can select a different rule. These four skills are the entry exercise for the [graduate course](graduate.md), which additionally assumes Bayesian inference and finite optimization.

**Reading order:** 1. Generate a table. 2. Read it backwards. 3. Price the two errors. 4. Solve the tree and challenge the model. [Harvard DBMI’s Clinical Decision Making area](https://dbmi.hms.harvard.edu/research-areas/clinical-decision-making) asks how decisions reflect values and fit a workflow; it lists BMI 704. This identifies the field, not the syllabus, a current offering, or a source for a theorem. We take a signal law as given: estimating it or training a classifier is a different problem.

## 1. From prevalence to joint counts

Start with a bag of 20 equally weighted tickets. Four carry hidden state 1 and sixteen carry state 0. Prevalence is the fraction in state 1 before a signal is seen. Sensitivity is the chance of $+$ given state 1; specificity is the chance of $-$ given state 0. Each is $3/4$ here. A likelihood fixes the observed sign and asks how probable it was *under each state*: the likelihoods of $+$ are $3/4$ in state 1 and $1/4$ in state 0. They are not probabilities of the states given $+$.

| Hidden state | $+$ | $-$ | Total |
| --- | ---: | ---: | ---: |
| 1 | 3 | 1 | 4 |
| 0 | 4 | 12 | 16 |
| Total | 7 | 13 | 20 |

**Build it.** For prior $p$ and conditional rates $s,t$ in $[0,1]$, the four joint masses in row order are $ps,p(1-s),(1-p)(1-t),(1-p)t$. Multiply along each branch; add disjoint cells down a column. Check that the entries sum to one. Interpreting rates as conditional frequencies from a table requires a nonempty state row. See [test masses](../../predictive-values-of-diagnostic-tests/diagnostic-test-masses.md) and OpenStax, *Introductory Statistics 2e*, [§3.3, multiplication and addition rules](https://openstax.org/books/introductory-statistics-2e/pages/3-3-two-basic-rules-of-probability).

## 2. Read a column, not a row

Keep only tickets with the observed sign. For any sign of positive probability, the posterior probability of state 1 is the mass of the state-1 cell divided by the whole column. Thus $q_+=3/7$, while $q_-=1/13$. The second number is **not** the negative predictive value: that is the chance of state 0 after $-$, namely $12/13$. Compare [positive predictive value](../../predictive-values-of-diagnostic-tests/diagnostic-ppv.md) and [negative predictive value](../../predictive-values-of-diagnostic-tests/diagnostic-npv.md).

**Remove a hypothesis.** Keep both states possible but let the signal always be negative. The positive column is empty. Its posterior would be $0/0$, not a numerical prediction. One can assign an action on that unreachable branch without changing any pre-observation average; that does not make its posterior defined.

## 3. Price an action rather than a prediction

Suppose the loss for A is 1 in state 0 and 0 in state 1; for B it is 0 in state 0 and 2 in state 1. An equivalent utility is minus the loss. Given any posterior $q$ for state 1, compute a probability-weighted loss for each action:

$$
L_A(q)=1-q,\qquad L_B(q)=2q.
$$

Choose the smaller number. Solving $1-q<2q$ gives A for $q>1/3$, B for $q<1/3$, and both at $q=1/3$ (loss $2/3$). The [binary cost rule](../binary-unequal-cost-bayes-adapter/binary-cost-rule.md) compares weighted costs; its [tie convention](../binary-unequal-cost-bayes-adapter/binary-cost-rule-of-tie.md) can select either action. **Change the preference, not the signal:** if both mistakes cost 1, the threshold is $1/2$ instead. What changes on $+$? B now wins, even though its posterior has not moved.

The threshold tree in [MIT HST.950J, lecture 10, “Decision Support via Probabilities and Utilities”](https://ocw.mit.edu/courses/hst-950j-biomedical-computing-fall-2010/2b20d73cc52c9fa5a79a23970e80fa3b_MITHST_950JF10_lec10.pdf) motivates this calculation. The numbers and preferences here do not come from that lecture or from patients.

## 4. Capstone: fold the tree back to its root

Draw the root twice: **act now** or **see the sign and then act**. Mark a choice node by a minimum; mark a chance node by a weighted average. At the first root $q=1/5$: A costs $4/5$, B costs $2/5$, so take B. For the second tree, solve the choice at each branch first:

| Sign | Chance | Loss of A | Loss of B | Best |
| --- | ---: | ---: | ---: | --- |
| $+$ | $7/20$ | $4/7$ | $6/7$ | A |
| $-$ | $13/20$ | $12/13$ | $2/13$ | B |

Average the chosen losses, not the signs: $(7/20)(4/7)+(13/20)(2/13)=3/10$. Each summand is a [weighted loss contribution](../weighted-score-contribution.md) for the action selected on that sign. Check directly: the four state-0 positive tickets incur one unit each, the one state-1 negative ticket incurs two, and the other fifteen cost zero. Six loss units on twenty tickets give the same answer.

**Accuracy challenge.** Interpreting A as a prediction of 1, following the sign is correct on $15/20$ tickets. Always predicting 0 is correct on $16/20$. Which rule is better? Always B wins on accuracy, but costs $8/20$ rather than $6/20$ under the specified preferences. State the criterion before ranking rules. The [graduate capstone](graduate.md) asks how much to pay for the difference.

**Frontier exercise (empirical).** Would showing joint counts rather than conditional percentages help learners choose the lower-loss action, not merely compute the posterior? [McDowell and Jacobs (2017), abstract](https://pubmed.ncbi.nlm.nih.gov/29048176/), reviews format effects on Bayesian reasoning and distinguishes inference from choice. To answer this narrower question, randomly assign formats of the *same invented tickets*, keep the payoffs and question fixed, and compare aggregate proportions getting the action right, with uncertainty. Neither the table nor that review establishes the result for this exercise.
