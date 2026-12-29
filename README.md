# Possible sizes of rational sequence families closed under finite changes

## Original statement

For every cardinal $\kappa$, a nonempty family $S\subseteq\mathbb Q^{\mathbb N}$ of size $\kappa$ that is closed under finite changes exists if and only if $\aleph_0\le\kappa\le 2^{\aleph_0}$. Here closure means that for every $x\in S$ and $y\in\mathbb Q^{\mathbb N}$, if there exists $n\in\mathbb N$ such that $x_i=y_i$ for all $i\ge n$, then $y\in S$.

## Source or original work

C. M. Hong, Zenodo preprint on Russell’s extension of Cantor’s theorem to rational sequences, version 1.0 (2026), Section 2, paragraph beginning More generally, p. 2.

## Definitions and assumptions

Assume the axiom of choice. The cardinal $\kappa$ ranges over cardinalities of small types.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Russell’s Extension of Cantor’s Theorem Fails for Rational Sequences

https://zenodo.org/records/25729880/files/Russell%27s_Extension_of_Cantor%27s_Theorem_Fails_for_%E2%84%9A%5E%E2%84%95.pdf

Paper 6b339806b92476912f36744e / 5 / root

SHA-256: d83700f16a00faed3d119250ffe82f7e47d987e6e263157647fd20e4d1374ecf

Section 2, paragraph beginning More generally, p. 2

More generally, with choice, a nonempty family of rational sequences closed under finite changes can have any cardinality $\aleph_0\leq\kappa\leq\mathfrak c$. A coordinate line gives the lower bound and Theorem 1 the upper bound. For any such $\kappa$, start with $\kappa$ sequences and adjoin all their finite changes. An original sequence and a finite replacement prefix specify each result. There are countably many such prefixes, so the size remains $\kappa$ since $\kappa\cdot\aleph_0=\kappa$ for infinite $\kappa$.
