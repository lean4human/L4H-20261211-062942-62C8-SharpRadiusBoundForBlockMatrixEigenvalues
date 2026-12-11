# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sharpness of the additive radius bound for block matrix eigenvalues

## Original statement

    For every $r>0$ and $\varepsilon>0$, do there exist a positive integer $n$, matrices $A,N,B\in\mathbb C^{n\times n}$, a center $c\in\mathbb C$, and an index $j\in\{0,\ldots,n-1\}$ such that $N$ is normal, its spectrum is contained in the closed disk $\{z\in\mathbb C: |z-c|\le r\}$, the block matrix
    $$M=\begin{bmatrix}A&N\\N^*&B\end{bmatrix}$$
    is positive semidefinite, and
    $$\lambda_{1+2j}(M)\ge\lambda_{1+j}(A+B)+r-\varepsilon\,?$$

## Source or original work

    Jean-Christophe Bourin and Eun-Young Lee, Eigenvalue inequalities for positive block matrices with the inradius of the numerical range. Section Two, Question Two dot Five, first question, printed page five.

## Definitions and assumptions

    The symbol $N^*$ denotes conjugate transpose, and normality means $N^*N=NN^*$. For a Hermitian $d\times d$ matrix $S$, write $\lambda_1(S)\ge\cdots\ge\lambda_d(S)$ for its eigenvalues in decreasing order, counted with multiplicity. The positivity of $M$ makes both $M$ and $A+B$ Hermitian.
