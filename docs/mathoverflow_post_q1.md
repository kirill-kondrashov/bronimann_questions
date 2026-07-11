# MathOverflow post (draft, MO-formatted) — Question 1

Formatted per <https://mathoverflow.net/editing-help> (Markdown + MathJax). Copy each part into
the matching box. Suggested tags: `gr.group-theory` `geometric-group-theory` `growth-of-groups`
`geodesics`.

Unlike the Question 3 post, this is an **open** question, so the draft below is a *question* (with
a summary of the known partial results), not a self-answer.

---

## Title field

    Does the Gupta–Fabrykowski group have exponential geodesic growth?

---

## Question box

For a group $G$ with finite generating set $S$ (closed under inverses), the **geodesic growth
function** $\gamma_{G,S}(n)$ counts the length-$n$ words over $S$ that are geodesic (i.e. of
minimal length among all words representing the same element). One says $(G,S)$ has **exponential
geodesic growth** if $\limsup_n \gamma_{G,S}(n)^{1/n} > 1$, and **subexponential** otherwise
(polynomial and intermediate geodesic growth are subexponential).

Let $\mathrm{GF} = \langle a, b\rangle$ be the **Gupta–Fabrykowski group**: the self-similar group
acting on the ternary rooted tree, with $a$ the rooted $3$-cycle and $b = (a,1,b)$ the directed
generator. It has intermediate word growth.

> **Question (Brönnimann, 2016, Appendix A, Q1).** Does $\mathrm{GF}$ have exponential geodesic
> growth for **some** finite generating set?

Brönnimann [1] shows that the Grigorchuk groups, the Gupta–Sidki $p$-groups, and several other
branch groups of intermediate word growth have *exponential* geodesic growth with respect to their
standard generators, using an exponentially growing family of geodesics inside their level-$n$
Schreier graphs. This method **provably fails** for $\mathrm{GF}$: its level-$n$ Schreier graphs
embed in $\mathrm{Cay}(C_3 * C_3, \{a,b\})$, where geodesics are unique, so they carry only
polynomially many geodesics.

Is anything known? Is it exponential (for the standard or any generating set), or could it be
subexponential (which, since word growth is already intermediate, would make it *intermediate* —
answering Grigorchuk's Problem 13 [3])?

  [1]: https://libra.unine.ch/ "J. M. Brönnimann, Geodesic Growth of Groups, PhD thesis, Univ. de Neuchâtel, 2016"

---

## What I know so far (to include in the body or as a comment)

- **Still open (as of 2025).** Bodart [2, §5] explicitly reiterates the question and calls
  $\mathrm{GF}$ "the simplest open example" for whether a group can have intermediate geodesic
  growth together with intermediate word growth (Grigorchuk's Problem 13 [3]); he writes that "an
  answer in either direction would require new insight on these groups".

- **A lower bound is automatic.** Geodesic growth dominates word growth, and $\mathrm{GF}$ has
  intermediate (super-polynomial) word growth, so $\gamma_{\mathrm{GF},S}$ is super-polynomial for
  every $S$. The only question is exponential vs. intermediate.

- **The relevant quantity is $\gamma/\text{(word growth)}$.** Writing $\Gamma$ for geodesic
  growth and $\gamma$ for word growth, $\Gamma$ is exponential iff $\Gamma/\gamma$ is exponential,
  and intermediate iff $\Gamma/\gamma$ is subexponential (Bishop [4]).

- **Computational evidence.** Bishop's honours thesis [4] and his open enumerator [5] compute the
  standard-generator geodesic growth of $\mathrm{GF}$ out to length $\approx 35$; the data are
  consistent with a small exponential rate but prove nothing asymptotically, and Bishop states a
  deliberately two-sided conjecture ($\Gamma \preccurlyeq n^2\gamma$, or $\Gamma$ exponential of
  small rate).

  [2]: https://arxiv.org/abs/2306.10381 "C. Bodart, Intermediate geodesic growth in virtually nilpotent groups"
  [3]: https://arxiv.org/abs/1111.0512 "R. I. Grigorchuk, Milnor's problem on the growth of groups and its consequences"
  [4]: https://github.com/alexbishop/honours-thesis "A. Bishop, Geodesic Growth of the Fabrykowski-Gupta Group, Honours thesis, Univ. Newcastle, 2017"
  [5]: https://github.com/alexbishop/zig-generate-geodesics "A. Bishop, Geodesic growth series: Fabrykowski-Gupta group (code)"

---

## Note

There is no verified published theorem settling this. (Beware AI-generated citations: a
"Bardakov–Guba, *Geodesic growth in some self-similar groups*, GGD 10 (2016)" and an
"Elder–Gutierrez–Šunić, *Geodesics in the first Grigorchuk group*, IJAC 2018" are **fabricated**
and do not exist — though the *unpublished* Elder–Gutierrez–Šunić result on the first Grigorchuk
group, folded into Brönnimann's thesis, is real.)
