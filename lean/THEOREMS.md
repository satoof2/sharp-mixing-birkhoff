# 原稿から Lean の証明を探す

対象は *Sharp Mixing Times for Reflected Brownian Motion on the Birkhoff Polytope* の
定理3件、系2件、命題9件、補題25件。番号は本文に従う。16.1 と 18.2 には TeX のラベルがない。
ファイルへのリンクでは共通の名前空間 `BirkhoffMix.` を省略した。

主結論を使うときは [標準集約](BirkhoffMix/Audit.lean) と
[利用例](scripts/StandardChecks.lean) を参照。途中の評価には、対象の過程や核の性質を
引数にした一般形もある。各行は対応する証明の入口を示す。実際の量化や引数は
各宣言の型で確認できる。

| 番号 | 原稿位置 | 内容 | Lean 宣言 |
|---|---|---|---|
| 3.1 | intro.tex:166 | 両始点の混合時刻と臨界点を除く極限 | [`Audit.continuous`](BirkhoffMix/Audit.lean)、[`Audit.continuous_step`](BirkhoffMix/Audit.lean) |
| 3.2 | intro.tex:197 | 始点と水準を別々に選んだ混合時刻の比 | [`Audit.continuous_ratio`](BirkhoffMix/Audit.lean) |
| 3.3 | intro.tex:212 | 固定水準での窓幅 | [`Audit.standard_window`](BirkhoffMix/Audit.lean)、[`Audit.standard_window_start`](BirkhoffMix/Audit.lean) |
| 3.4 | intro.tex:229 | 時刻 1/(2k) の最大成分 | [`Vanish.vanish_unit`](BirkhoffMix/Vanish.lean)、[`Audit.vanish`](BirkhoffMix/Canonical.lean) |
| 5.1 | applications.tex:17 | 行と列の反射量の下界 | [`RowRate.rowRate`](BirkhoffMix/RowRate.lean)、[`Canonical.row_rate`](BirkhoffMix/Canonical.lean) |
| 5.2 | applications.tex:39 | 全成分の平均反射量の下界 | [`Average.average`](BirkhoffMix/Average.lean)、[`Canonical.average_rate`](BirkhoffMix/Canonical.lean) |
| 5.3 | applications.tex:68 | H と Q の同時比較 | [`Contact.comparison`](BirkhoffMix/Contact.lean)、[`Canonical.comparison`](BirkhoffMix/Canonical.lean) |
| 6.1 | applications.tex:99 | 後半の時刻で全成分を対数で抑える評価 | [`Small.small_cells`](BirkhoffMix/Small.lean)、[`Canonical.small_cells`](BirkhoffMix/Canonical.lean) |
| 6.2 | applications.tex:118 | エントロピー条件下の二乗輸送費 | [`transport`](BirkhoffMix/Transport.lean)、[`eventually_transport`](BirkhoffMix/Transport.lean) |
| 7.1 | applications.tex:185 | 全始点・全時刻の比較と初到達時刻の最大誤差 | [`Audit.profile`](BirkhoffMix/Audit.lean)、[`Audit.profile_sup`](BirkhoffMix/Audit.lean)、[`Audit.crossing`](BirkhoffMix/Audit.lean) |
| 7.2 | applications.tex:205 | 離散時刻と距離の反復極限 | [`Audit.discrete`](BirkhoffMix/Audit.lean)、[`Iterated.first_passage`](BirkhoffMix/Passage.lean) |
| 7.3 | applications.tex:221 | 対角線 n = k 上の障害と正規化した初到達時刻の発散 | [`obstruction`](BirkhoffMix/Obstruction.lean)、[`Iterated.diagonal_diverges`](BirkhoffMix/Passage.lean) |
| 8.1 | applications.tex:242 | 区間の熱密度、両端点での最大値、有限鎖のスペクトル | [`Audit.segment_density`](BirkhoffMix/Audit.lean)、[`Audit.segment_endpoint`](BirkhoffMix/Audit.lean)、[`SegmentFinite.spectrum_K`](BirkhoffMix/SegmentFinite.lean) |
| 9.1 | foundation.tex:13 | Neumann 過程の反射表示 | [`reflection`](BirkhoffMix/Reflect.lean)、[`Canonical.realization`](BirkhoffMix/Canonical.lean) |
| 9.2 | foundation.tex:93 | 二乗和の伊藤公式と一様評価 | [`ReflectedRealization.energy_identity`](BirkhoffMix/Ito.lean)、[`ito_uniform`](BirkhoffMix/Ito.lean) |
| 10.1 | foundation.tex:144 | 頂点始点の早い時刻での下界 | [`early`](BirkhoffMix/Early.lean)、[`Audit.early_time`](BirkhoffMix/Canonical.lean) |
| 10.2 | foundation.tex:177 | 一成分の生存関数と二次モーメント | [`cell_tail`](BirkhoffMix/Tail.lean) |
| 10.3 | foundation.tex:194 | 二つのスケールの Poincaré 定数 | [`gap_bounds`](BirkhoffMix/Gap.lean)、[`isotropicCheegerBound`](BirkhoffMix/Concavity/KLS.lean)、[`Audit.gap`](BirkhoffMix/Audit.lean) |
| 11.1 | local.tex:15 | 有限格子の選択と最大点での期待値 | [`exists_gridGain`](BirkhoffMix/Grid.lean)、[`grid_selected_mean`](BirkhoffMix/Grid.lean) |
| 11.2 | local.tex:63 | 格子区間の重なり | [`Overlap.overlap`](BirkhoffMix/Overlap.lean) |
| 12.1 | local.tex:95 | 格子上の一様な下界 | [`Global.global_grid`](BirkhoffMix/Global.lean) |
| 13.1 | local.tex:191 | コピーの同時近似 | [`Copy.allCopiesClose`](BirkhoffMix/Copy.lean) |
| 14.1 | local.tex:245 | 列対ごとのマッチング | [`Matching.matching_brownian`](BirkhoffMix/Matching.lean) |
| 14.2 | local.tex:282 | 中央値による推定の平均誤差 | [`Median.medianMeanError`](BirkhoffMix/Median.lean) |
| 15.1 | local.tex:355 | 二進の水準選択 | [`Dyadic.exists_threshold_for_row`](BirkhoffMix/Dyadic.lean) |
| 15.2 | local.tex:372 | 行・列の観測点での下界 | [`Row.oneRowLower`](BirkhoffMix/Row.lean)、[`Row.endpointLower`](BirkhoffMix/Row.lean) |
| 15.3 | local.tex:403 | 区間費用の一様評価 | [`Cost.cost_at`](BirkhoffMix/Cost.lean) |
| 16.1 | barrier.tex:22 | H の全小区間での増分 | [`Increment.increment`](BirkhoffMix/Increment.lean) |
| 17.1 | barrier.tex:127 | 短い区間を含む評価 | [`Slide.slide_at`](BirkhoffMix/Slide.lean) |
| 17.2 | barrier.tex:149 | 任意の再開時刻からの上界 | [`Restart.restart_at`](BirkhoffMix/Restart.lean) |
| 18.1 | entropy.tex:15 | 相対体積の対数の下界 | [`log_relative_volume_lower`](BirkhoffMix/Volume.lean) |
| 18.2 | entropy.tex:69 | 座標の不一致数を抑えるカップリング | [`exists_coordinate_coupling`](BirkhoffMix/Coupling.lean) |
| 19.1 | entropy.tex:110 | 熱発展後の相対エントロピー | [`smoothing`](BirkhoffMix/Smoothing.lean) |
| 20.1 | lattice.tex:12 | 格子の被覆半径、濃度、弱収束 | [`lattice_spec`](BirkhoffMix/Lattice.lean) |
| 21.1 | lattice.tex:71 | グラフ球の体積成長と倍加条件 | [`ballGrowth`](BirkhoffMix/GraphPI.lean)、[`graphDoubling`](BirkhoffMix/GraphPI.lean) |
| 21.2 | lattice.tex:94 | 拡大球上の Poincaré 不等式 | [`largePI`](BirkhoffMix/GraphPI.lean) |
| 21.3 | lattice.tex:133 | 倍半径の球上の局所 Poincaré 不等式 | [`localPI2`](BirkhoffMix/GraphPI.lean) |
| 22.1 | lattice.tex:164 | 無限積グラフから有限鎖へのガウス評価と Harnack 不等式の移送 | [`transfer`](BirkhoffMix/Transfer.lean)、[`uniformFiniteGaussianAndPHI`](BirkhoffMix/Delmotte/Handoff.lean) |
| 23.1 | limit.tex:18 | Dirichlet 形式とフレームの恒等式 | [`Energy.energy`](BirkhoffMix/Energy.lean) |

## 証明の読み方

* 定理 3.1 の上界は [Upper](BirkhoffMix/Upper.lean) で構成される。補題 10.3 で使う
  対数型の定数は [KLS](BirkhoffMix/Concavity/KLS.lean) が BKL の普遍上界から導出する。
  第19章末の改善版は [WindowBKL](BirkhoffMix/WindowBKL.lean) を別途 import する。
* 補題 22.1 は無限グラフ上の [Delmotte の定理](BirkhoffMix/Delmotte/Complete.lean) を
  表と整数の積に適用する。積の各座標の周辺分布を経て有限版を得る。
* 定理 7.1 の同定には [部分列のコンパクト性](BirkhoffMix/Compact.lean)、
  [弱形式](BirkhoffMix/Weak.lean)、[一意性](BirkhoffMix/Unique.lean) を使う。
  [初到達時刻](BirkhoffMix/Passage.lean) の存在には固定した k, n での正の遷移密度を使う。
  定理 7.2 の極限の順序を入れ替える必要はない。
