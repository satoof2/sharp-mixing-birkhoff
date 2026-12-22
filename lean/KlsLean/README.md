# kls-lean の Lean 4.36.0 への移植

[BirkhoffMix の等周評価](../BirkhoffMix/Concavity/KLS.lean)を Lean 4.36.0 で検査するためのローカル Lake パッケージ。

## 証明の入口

[BirkhoffMix.Concavity](../BirkhoffMix/Concavity.lean) は Brunn–Minkowski、Prékopa–Leindler による周辺化、セルの生存関数の対数凹性と、等周評価を使うための型を提供する。既存の依存が準備できていれば、このモジュールや `BirkhoffMix.Gap` のビルドで kls-lean を取得する必要はない。

[BirkhoffMix.Concavity.KLS](../BirkhoffMix/Concavity/KLS.lean) を読み込むと、次の定理を使える。

| 定理 | 結論 |
| --- | --- |
| `BirkhoffMix.exists_universal_inverseCheeger` | 次元、空間、確率測度によらない正の逆 Cheeger 上界が存在する |
| `BirkhoffMix.isotropicCheegerBound` | 次元 `n ≥ 2` で逆 Cheeger 定数は `C * √(log n)` 以下 |
| `BirkhoffMix.relativeUniform_cheeger_of_isotropicScale` | 正の標準偏差 `σ` で割って等方的になる相対一様分布の逆 Cheeger 上界は `D * σ` |
| `BirkhoffMix.concavity` | `LogConcaveToolbox ∧ IsotropicCheegerBound` |

対象は有限次元実内積空間上で Prékopa–Leindler 不等式を満たす、平均 0、共分散が恒等写像の確率測度。コンパクト集合の指示関数で不等式を検査し、方向別の二次モーメントを偏極して kls-lean の仮定を得る。等方性からアフィン台は全空間に一致する。可測集合とその正半径の近傍の測度差を使うことで、外側 Minkowski 境界の定義を合わせる。

原稿の補題 10.3 は [Klartag の対数評価](https://arxiv.org/abs/2303.14938) を使う。この移植では [Bizeul–Klartag–Lehec](https://arxiv.org/abs/2610.05474v1) の定理 1.1 の Lean 証明と対数凹測度の Buser 比較を組み合わせる。普遍 Poincaré 上界を `K` とすると `D = √(π K)`、`C = D / √(log 2)` と取れる。`D` は次元を選ぶ前に固定でき、0 次元と 1 次元にも適用できる。

[標準集約](../BirkhoffMix/Audit.lean) の連続極限・窓幅・離散極限は、この BKL の証明を経由する。`BirkhoffMix.gap_bounds BirkhoffMix.isotropicCheegerBound` が補題 10.3 の対数評価を与える。[改善版の窓幅](../BirkhoffMix/WindowBKL.lean)は同じ BKL 定理を使い、別にビルドして検査する。依存の経路と公理は [監査記録](../AUDIT.md) を参照。

## BKL の証明を読む

上流の [Poincare.lean の36–49行](https://github.com/human-ai-mathematics/kls-lean/blob/1f4d307125998f556ae6c74025b68625a74fadf8/formalization/FunctionalInequalities/KLS/BKL/Poincare.lean#L36-L49) に
`exists_isotropicBound` の証明がある。移植差分はこのファイルを変更しない。
この証明は [Reduction.lean](https://github.com/human-ai-mathematics/kls-lean/blob/1f4d307125998f556ae6c74025b68625a74fadf8/formalization/FunctionalInequalities/KLS/BKL/Reduction.lean) の
`localSlope_le_of_cumulantBound_all` に、[Cumulant/Bound.lean](https://github.com/human-ai-mathematics/kls-lean/blob/1f4d307125998f556ae6c74025b68625a74fadf8/formalization/FunctionalInequalities/KLS/BKL/Cumulant/Bound.lean) の
`cumulantBound_153` を適用する。
ビルド後のローカルファイルは `KlsLean/.lake/<patchedTree>/formalization/FunctionalInequalities/KLS/BKL/` にある。

## 取得元と固定版

- [human-ai-mathematics/kls-lean](https://github.com/human-ai-mathematics/kls-lean/tree/1f4d307125998f556ae6c74025b68625a74fadf8) のコミット `1f4d307125998f556ae6c74025b68625a74fadf8`。上流の Lean は 4.35.0。ライセンスは [Apache-2.0](LICENSE)。
- [上流の確率解析ライブラリの記録](https://github.com/human-ai-mathematics/kls-lean/blob/1f4d307125998f556ae6c74025b68625a74fadf8/formalization/vendor/README.md) に BrownianMotion と LevyStochCalc の取得元と版がある。著作権表示と各ライブラリの LICENSE は取得先に残す。
- mathlib と TauCeti は親の [lake-manifest.json](../lake-manifest.json) に合わせる。KLS の閉包は FunctionalInequalities 539、LevyStochCalc 190、BrownianMotion 42 モジュール。Kolmogorov 拡張は mathlib に含まれる版を使う。

[lakefile.lean](lakefile.lean) の `prepareSources` は初回に Git で指定コミットを取得し、[lean436.patch](lean436.patch) を適用する。適用後の Git ツリーを `patchedTree` と照合し、作業ツリーの変更も検査する。取得先は `KlsLean/.lake/<patchedTree>/`。上流の Lake 設定やビルド成果物は利用しない。移植差分はインポート先、改名された API、重複宣言、証明手順と計算可能性の調整を含む。変更したソースには先頭に注記が付く。

## 検証

[親パッケージ](../) のディレクトリから実行する。`BirkhoffMix.Concavity.KLS` の初回ビルドでは GitHub から Git でソースを取得し、移植した 771 モジュールをコンパイルする。同じ版の再検査には取得済みのソースを使う。KLS の取得と差分適用だけを検査するには `lake build @KlsLean/prepareSources` を使う。

```sh
lake build BirkhoffMix.Concavity
lake build BirkhoffMix.Concavity.KLS
lake env lean --stdin <<'LEAN'
module
import BirkhoffMix.Concavity.KLS
import KlsLean
open BirkhoffMix FunctionalInequalities.KLS
#check concavity
example : LogConcaveToolbox ∧ IsotropicCheegerBound := concavity
#print IsotropicCheegerBound
#print CheegerAdmissible
#print axioms BKL.Localization.exists_isotropicBound
#print axioms LogConcave.inverseScale_sq_le_pi_literature
#print axioms logConcaveToolbox
#print axioms exists_universal_inverseCheeger
#print axioms isotropicCheegerBound
#print axioms relativeUniform_cheeger_of_isotropicScale
#print axioms concavity
LEAN
```

公理の一覧が `propext`、`Classical.choice`、`Quot.sound` の部分集合に収まることを確認する。コンパイル済みの証明を Lean カーネルで再検査するには `lake env leanchecker -v BirkhoffMix.Concavity.KLS` を実行する。
