# aimath — Effective Diophantine Consequences of Arithmetic Tensor Geometry (Lean 4 Verified)

**基于 OpenAI “算术张量几何（Arithmetic Tensor Geometry, ATG）” 有效 $abc$ 定理的四项公开数论猜想显式界与零依赖 Lean 4 形式化验证**

[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blue.svg)](https://lean-lang.org/)
[![Axioms](https://img.shields.io/badge/Axioms-Core%20Only%20(Zero%20sorry)-brightgreen.svg)](Check.lean)
[![Paper](https://img.shields.io/badge/Paper-PDF-red.svg)](paper/paper.pdf)

---

## 简介 / Overview

2026 年 12 月，OpenAI 在 [`openai/math`](https://github.com/openai/math) 仓库中提出了全新的跨学科数学框架——**算术张量几何（Arithmetic Tensor Geometry, ATG）**，并给出了带显式可计算上界 $\operatorname{cutoff}(\delta)$ 的有效 $abc$ 猜想（`OAI.NumberTheory.ABC.Effective.explicit_abc_bound`，已附带 Lean 4 形式化证明）。

本仓库以完全纯自然数（Pure `Nat`）、**零外部依赖（Zero Mathlib）** 的 Lean 4 (`v4.33.1`) 代码，将 OpenAI 的 ATG `EffectiveABC` 定理精确推进至**四项截至 2026 年 12 月 17 日仍未被 `openai/math` 覆盖的著名公开数论猜想**，给出**完全显式、可计算的封闭整数上界**与**零 `sorry`、零自定义公理**的机器证明，并附带完整学术论文 PDF：

- 📄 **学术论文 PDF**：[`paper/paper.pdf`](paper/paper.pdf)（源码见 [`paper/paper.tex`](paper/paper.tex)）
- ✅ **Lean 4 公理审计脚本**：[`Check.lean`](Check.lean)

---

## 核心成果清单 / Main Formalized Results

设 $K_{\delta} = \operatorname{cutoff}(\delta) \in \mathbb{N}_{\ge 1}$ 为 OpenAI ATG `EffectiveABC` 在有理增量 $\delta = 1/r$ 下的显式常数，其无损整数幂等价接口为 `ATG.EffectiveABCAt r K`：
$$c^r \le K^r \cdot \operatorname{rad}(abc)^{r+1} \qquad (\forall\, a,b,c \ge 1,\; a+b=c,\; \gcd(a,b)=1).$$

| # | 公开数学问题 / Open Problem | 核心显式定量定理 / Explicit Effective Bound | Lean 4 定理名 | 依赖公理 (`#print axioms`) |
| :-: | :--- | :--- | :--- | :--- |
| **1** | **Fermat–Catalan 猜想**<br>($a^m + b^n = c^k,\; \frac{1}{m}+\frac{1}{n}+\frac{1}{k} < 1$)<br>*补全 Beal 猜想遗留的全部含指数 2 情形* | $c^k \le K_{1/83}^{83}$；且当 $a,b,c \ge 2$ 时，六元组全部坐标满足 $\max(a,b,c,m,n,k) < K_{1/83}^{83}$ | [`ATG.effective_fermat_catalan`](ATG/FermatCatalan.lean)<br>[`ATG.effective_fermat_catalan_all_coords`](ATG/FermatCatalan.lean) | `[propext, Quot.sound]` |
| **2** | **广义 & 经典 Pillai 猜想**<br>($A x^m - B y^n = C$)<br>*含 `google-deepmind/formal-conjectures` Issue #1766* | 广义（$(m,n)\neq(2,2)$）：$A x^m \le K_{1/11}^{11} A^{12} B^{12} C^{23}$<br>经典（$A=B=1$，含 $m=n=2$）：$x^m \le K_{1/11}^{11} C^{23}$ | [`ATG.effective_generalized_pillai`](ATG/Pillai.lean)<br>[`ATG.effective_classical_pillai`](ATG/Pillai.lean) | `[propext, Classical.choice, Quot.sound]` |
| **3** | **弱 Hall 猜想（1971）**<br>($|x^3 - y^2| \gg_\varepsilon x^{1/2-\varepsilon}$)<br>*无需假设 $\gcd(x,y)=1$* | 对任意整数 $r \ge 6$ 与任意 $x^3 \neq y^2$：<br>$x^{r-5} \le 2^{r+1} K_{1/r}^{2r}\, |x^3 - y^2|^{2r+2}$<br>（指数 $\frac{1}{2} - \frac{6}{2r+2} \to \frac{1}{2}$） | [`ATG.effective_weak_hall`](ATG/Hall.lean) | `[propext, Quot.sound]` |
| **4** | **无穷多非 Wieferich 素数**<br>($a^{p-1} \not\equiv 1 \pmod{p^2}$) | 对任意底数 $a \ge 2$ 与阈值 $N$，令 $n = K_{1/2}^4 a^6 (N!)^3 + 1$，存在素数 $p$ 满足 $N < p < a^n$ 且 $a^{p-1} \not\equiv 1 \pmod{p^2}$ | [`ATG.effective_nonWieferich_gt`](ATG/NonWieferich.lean)<br>[`ATG.infinitely_many_nonWieferich_primes`](ATG/NonWieferich.lean) | `[propext, Classical.choice, Quot.sound]` |

> **学术严谨声明（Epistemic Transparency）**：本仓库中所有四项主定理均将 OpenAI 已在 Lean 4 中形式化的 ATG `EffectiveABC`（其等价整数幂形式 `EffectiveABCAt r K`）作为**显式定理前提参数**传入，绝不引入任何全局 `axiom` 或 `sorry`。由此保证本仓库的逻辑推演在 Lean 4 内核层面 100% 绝对自洽，同时清晰界定与 `openai/math` 底层 ATG 手稿同行评议进程之间的接口边界。

---

## 代码结构 / Repository Layout

```text
.
├── lean-toolchain          # leanprover/lean4:v4.33.1
├── lakefile.toml           # 零外部依赖纯 Lean 4 工程配置
├── ATG.lean                # 顶层模块入口
├── ATG/
│   ├── Arithmetic.lean     # 1,160+ 行从零构建的核心数论库（素数、Euclid 引理、rad、强幂、平方自由-强幂分解、费马小定理、非 Wieferich 判据）
│   ├── FermatCatalan.lean  # Hurwitz 埃及分数间隙引理 + 有效 Fermat–Catalan 定理
│   ├── Pillai.lean         # 有效广义 Pillai 猜想 + 经典 Pillai 猜想
│   ├── Hall.lean           # 有效弱 Hall 猜想（无互质前提）
│   └── NonWieferich.lean   # 有效无穷多非 Wieferich 素数定理
├── Check.lean              # 全量 #print axioms 公理审计脚本
├── paper/
│   ├── paper.tex           # AMS 格式完整学术论文 LaTeX 源码
│   └── paper.pdf           # 编译生成的学术论文 PDF
└── LICENSE                 # MIT License
```

---

## 本地一键复现验证 / Reproduce Locally

确保本机已安装 [`elan`](https://github.com/leanprover/elan)（将自动匹配 `leanprover/lean4:v4.33.1`，无需下载 Mathlib，数秒即可完成编译）：

```bash
lake build && lake env lean Check.lean
```

预期公理审计输出（零 `sorryAx`、零自定义 `axiom`、零 `Lean.ofReduceBool`）：

```text
Build completed successfully (8 jobs).
'ATG.IsPrime.dvd_mul' depends on axioms: [propext, Quot.sound]
'ATG.rad_mul_le' depends on axioms: [propext, Quot.sound]
'ATG.rad_pow' depends on axioms: [propext, Quot.sound]
'ATG.rad_sq_dvd_of_powerful' depends on axioms: [propext, Quot.sound]
'ATG.exists_squarefree_powerful_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATG.fermat_little' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATG.nonWieferich_of_exact_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATG.hurwitz_gap' depends on axioms: [propext, Quot.sound]
'ATG.effective_fermat_catalan' depends on axioms: [propext, Quot.sound]
'ATG.effective_fermat_catalan_all_coords' depends on axioms: [propext, Quot.sound]
'ATG.pillai_xy_sixth_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATG.effective_generalized_pillai' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATG.effective_generalized_pillai_all_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATG.effective_classical_pillai' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATG.effective_weak_hall' depends on axioms: [propext, Quot.sound]
'ATG.effective_nonWieferich_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATG.infinitely_many_nonWieferich_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
```
