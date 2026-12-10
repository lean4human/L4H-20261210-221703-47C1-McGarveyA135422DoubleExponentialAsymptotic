# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    McGarvey's double-exponential asymptotic conjecture for OEIS A135422

## Original statement

    Prove McGarvey's conjecture for the sequence of OEIS A135422. With the shift given in exact form by
    $$c=4+\frac{\log(\sqrt{5}\,\log\varphi/\log 4)}{\log\varphi},$$
    show that
    $$\lim_{n\to\infty}\frac{\varphi^{\varphi^{n-c}}}{a_n}=1.$$
    The OEIS entry gives the shift by the decimal approximation beginning $3.47348961175710091\ldots$. The displayed logarithmic expression is the exact specification used in the fixed formalization.

## Source or original work

    Gerald McGarvey, OEIS A135422, entry dated December 12, 2007. Pinned record, revision 8 dated October 14, 2016, lines 5–6 and 12–13 (recurrence, conjecture, offset and author).

## Definitions and assumptions

    Let $F_0=0$, $F_1=1$, and $F_{j+2}=F_j+F_{j+1}$ for every integer $j\ge 0$. Let $a_n$ be a sequence of natural numbers on the positive integers defined by
    $$a_1=1,\qquad a_n=\sum_{k=1}^{n-1}a_k^{F_{n-k}}\quad(n\ge 2).$$
    Let $\varphi=(1+\sqrt{5})/2$ be the golden ratio and let $\log$ be the natural logarithm. The limit is taken as the natural-number index tends to infinity, with both nested powers and division over the reals. The value of the sequence at index zero is irrelevant.
