# MathOverflow post (draft, MO-formatted)

Formatted per <https://mathoverflow.net/editing-help> (Markdown + MathJax). Copy each part into
the matching box. Suggested tags: `gr.group-theory` `geometric-group-theory` `growth-of-groups`.

---

## Title field

    Brönnimann's Question 3: a group with solvable word problem and irrational geodesic growth

---

## Question box

In his 2016 thesis [1], Brönnimann asks (Question 3):

> Is there a finitely generated group with **solvable word problem** whose **geodesic growth
> series is irrational**, i.e. not the Taylor expansion of a rational function?

Here the geodesic growth series is $\sum_{n\ge 0} a_n z^n$, where $a_n$ counts the length-$n$
geodesic words with respect to some finite generating set. "Irrational" is equivalent to $(a_n)$
satisfying no eventual linear recurrence with constant coefficients.

Is a positive answer known? I could not find it stated anywhere, so I am posting a self-answer
below.

  [1]: https://libra.unine.ch/ "J. M. Brönnimann, Geodesic Growth of Groups, PhD thesis, Univ. de Neuchâtel, 2016"

---

## Answer box

**Yes** — and it now follows immediately from a recent theorem of Bodart. The observation is
trivial, but seems worth recording, since Question 3 is still listed as open.

Bodart [2] exhibits an explicit finitely generated **virtually nilpotent** group $G$ (a virtually
Engel group on $\{a,a^{-1},t\}$) with **intermediate geodesic growth**:

$$\gamma(n)\ \asymp\ \exp\!\big(n^{3/5}\log n\big),$$

that is, super-polynomial but sub-exponential. That is all we need.

- **Solvable word problem.** $G$ is finitely generated and virtually nilpotent, hence residually
  finite (Mal'cev [3]) and finitely presented; a finitely presented residually finite group has
  decidable word problem.

- **Irrational growth.** If the series $\sum_n a_n z^n$ were rational, then $(a_n)$ would be an
  exponential-polynomial, $a_n=\sum_j p_j(n)\,\lambda_j^{\,n}$. For a sequence of non-negative
  integers this is either polynomially bounded (all $|\lambda_j|\le 1$) or grows like $\rho^n$
  with $\rho>1$ — polynomial or exponential, never intermediate. Bodart's estimate sits strictly
  in between, so the series cannot be rational.

Hence $G$ has solvable word problem and irrational geodesic growth. $\qquad\blacksquare$

The only real input is Bodart's growth estimate; steps above are standard. More generally, **any**
group with solvable word problem and intermediate geodesic growth answers the question.

I also checked this reduction in Lean 4 / mathlib, with Bodart's two-sided estimate isolated as
the single external input: <https://github.com/kirill-kondrashov/bronimann_questions>.

  [2]: https://arxiv.org/abs/2306.10381 "C. Bodart, Intermediate geodesic growth in virtually nilpotent groups"
  [3]: https://doi.org/10.1090/trans2/119 "A. I. Mal'cev, On homomorphisms onto finite groups, 1958"
