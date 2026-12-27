#!/usr/bin/env python3
"""Build the English and Chinese academic pages using the Python standard library."""

from datetime import date
from html import escape
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = json.loads((ROOT / 'data/site.json').read_text(encoding='utf-8'))
BASE = DATA['base_url'].rstrip('/')
UPDATED = date.fromisoformat(DATA['updated'])
PAGES = ('home', 'research', 'talks', 'about')
VISIBLE_PAPERS = [p for p in DATA['papers']
                  if p['status'] == 'published' or p.get('selected', False)]

WORDS = {
    'en': {
        'home': 'Home', 'research': 'Research', 'talks': 'Talks', 'about': 'About',
        'skip': 'Skip to content', 'nav': 'Main navigation', 'language': '中文',
        'language_label': 'Read this page in Chinese', 'interests': 'Research interests',
        'published': 'Published', 'preprints': 'Selected preprints', 'recent': 'Recent papers',
        'education': 'Education', 'contact': 'Contact', 'resources': 'Mathematical resources',
        'all_papers': 'Selected research papers', 'all_talks': 'Talks & short courses',
        'arxiv': 'arXiv profile', 'updated': 'Last update', 'about_heading': 'Education & contact',
        'talks_heading': 'Talks & short courses', 'home_title': 'Ergodic Theory and Mathematics | USTC',
        'description': {
            'home': 'Official academic homepage of Shuhao Zhang (张书豪), Ph.D. student in mathematics at the University of Science and Technology of China (USTC). Research in ergodic theory, topological dynamics, combinatorial number theory and fractal geometry; papers and preprints.',
            'research': 'Research and papers by Shuhao Zhang (张书豪), USTC: ergodic theory, topological dynamics, recurrence, independence, entropy and fractal geometry.',
            'talks': 'Academic talks and short courses by Shuhao Zhang (张书豪), USTC, in dynamical systems, ergodic theory and fractal geometry.',
            'about': 'Education and contact information for Shuhao Zhang (张书豪), Ph.D. student at the School of Mathematical Sciences, University of Science and Technology of China.'
        }
    },
    'zh': {
        'home': '首页', 'research': '研究', 'talks': '报告', 'about': '关于',
        'skip': '跳转到正文', 'nav': '主导航', 'language': 'English',
        'language_label': 'Read this page in English', 'interests': '研究方向',
        'published': '已发表论文', 'preprints': '部分预印本', 'recent': '近期论文',
        'education': '教育经历', 'contact': '联系方式', 'resources': '数学资源',
        'all_papers': '部分研究论文', 'all_talks': '学术报告与短课程',
        'arxiv': 'arXiv 主页', 'updated': '更新日期', 'about_heading': '教育经历与联系',
        'talks_heading': '学术报告与短课程', 'home_title': '基础数学与遍历论 · 中国科学技术大学',
        'description': {
            'home': '张书豪（Shuhao Zhang）学术个人主页，中国科学技术大学（中国科大、USTC）数学科学学院基础数学博士研究生。研究遍历理论、拓扑动力系统、组合数论和分形几何；论文、预印本与学术报告。',
            'research': '张书豪（Shuhao Zhang）的研究与论文：中国科学技术大学，遍历理论、拓扑动力系统、回复、独立性、熵与分形几何。',
            'talks': '张书豪（Shuhao Zhang）在动力系统、遍历理论与分形几何方向的学术报告及短课程。',
            'about': '张书豪（Shuhao Zhang）的教育经历与联系方式：中国科学技术大学数学科学学院基础数学硕博连读，导师为许雷叶、邵松。'
        }
    }
}


def url_for(page, lang):
    prefix = '/zh' if lang == 'zh' else ''
    return prefix + ('/' if page == 'home' else '/' + page + '/')


def absolute(page, lang):
    return BASE + url_for(page, lang)


def extlink(href, label, extra=''):
    return f'<a href="{escape(href, quote=True)}" target="_blank" rel="noopener noreferrer"{extra}>{label}</a>'


def date_label(value, lang):
    day = date.fromisoformat(value)
    if lang == 'zh':
        return f'{day.year} 年 {day.month} 月 {day.day} 日'
    months = ('Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec')
    return f'{day.day} {months[day.month - 1]} {day.year}'


def header(page, lang):
    w = WORDS[lang]
    nav = []
    for key in PAGES:
        current = ' aria-current="page"' if page == key else ''
        nav.append(f'<a href="{url_for(key, lang)}"{current}>{w[key]}</a>')
    other = 'en' if lang == 'zh' else 'zh'
    alternate_page = page if page in PAGES else 'home'
    nav.append(f'<a class="language-link" href="{url_for(alternate_page, other)}" lang="{"en" if other == "en" else "zh-Hans"}" hreflang="{"en" if other == "en" else "zh-Hans"}" aria-label="{w["language_label"]}">{w["language"]}</a>')
    return f'''<a class="skip-link" href="#main">{w['skip']}</a>
<header class="site-header">
  <div class="header-inner">
    <div class="header-contact"><span>{'中国科学技术大学' if lang == 'zh' else 'USTC'}</span><a href="mailto:{DATA['email']}">{DATA['email']}</a></div>
    <a class="site-name" href="{url_for('home', lang)}">Shuhao Zhang <span lang="zh-Hans">张书豪</span></a>
    <nav class="site-nav" aria-label="{w['nav']}">{''.join(nav)}</nav>
  </div>
</header>'''


def footer(lang):
    return f'''<footer class="page-footer"><p>© {UPDATED.year} Shuhao Zhang · {WORDS[lang]['updated']}: <time datetime="{DATA['updated']}">{date_label(DATA['updated'], lang)}</time></p></footer>'''


def profile_schema(lang):
    return {
        '@context': 'https://schema.org', '@type': 'ProfilePage',
        '@id': absolute('home', lang) + '#profile', 'url': absolute('home', lang),
        'name': 'Shuhao Zhang (张书豪)',
        'inLanguage': 'zh-Hans' if lang == 'zh' else 'en',
        'mainEntity': {
            '@type': 'Person', '@id': BASE + '/#person', 'name': 'Shuhao Zhang',
            'alternateName': '张书豪', 'url': BASE + '/',
            'email': 'mailto:' + DATA['email'],
            'jobTitle': 'Ph.D. student in mathematics',
            'affiliation': {'@type': 'CollegeOrUniversity', 'name': DATA['affiliation']['en'], 'alternateName': DATA['affiliation']['zh']},
            'sameAs': [DATA['arxiv'], DATA['orcid'], DATA['github_profile']],
            'knowsAbout': ['Ergodic theory', 'Topological dynamics', 'Combinatorial number theory', 'Fractal geometry']
        }
    }


def document(page, lang, body):
    w = WORDS[lang]
    title_section = w['home_title'] if page == 'home' else w[page]
    name = '张书豪 (Shuhao Zhang)' if page == 'home' and lang == 'zh' else 'Shuhao Zhang (张书豪)'
    title = f'{name} | {title_section}'
    alternate = '\n'.join(
        f'<link rel="alternate" hreflang="{code}" href="{absolute(page, language)}">'
        for code, language in [('en', 'en'), ('zh-Hans', 'zh'), ('x-default', 'en')]
    )
    schema = '\n<script type="application/ld+json">' + json.dumps(profile_schema(lang), ensure_ascii=False) + '</script>' if page == 'home' else ''
    return f'''<!doctype html>
<html lang="{'zh-Hans' if lang == 'zh' else 'en'}">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#ffffff">
<title>{escape(title)}</title>
<meta name="description" content="{escape(w['description'][page], quote=True)}">
<meta name="author" content="Shuhao Zhang (张书豪)">
<meta name="robots" content="index, follow">
<link rel="canonical" href="{absolute(page, lang)}">
{alternate}
<meta property="og:type" content="{'profile' if page in ('home', 'about') else 'website'}">
<meta property="og:title" content="{escape(title, quote=True)}">
<meta property="og:description" content="{escape(w['description'][page], quote=True)}">
<meta property="og:url" content="{absolute(page, lang)}">
<meta property="og:site_name" content="Shuhao Zhang · 张书豪">
<meta property="og:locale" content="{'zh_CN' if lang == 'zh' else 'en_US'}">
<link rel="icon" href="/favicon.svg" type="image/svg+xml">
<link rel="stylesheet" href="/styles.css">
<script src="/main.js" defer></script>{schema}
</head>
<body>
{header(page, lang)}
<main id="main" class="page {page}-page">
{body}
</main>
{footer(lang)}
</body>
</html>
'''


def paper_links(paper, lang):
    links = []
    for item in paper['links']:
        link = item.get(lang, item)
        aria = escape(link['aria_label'], quote=True)
        links.append(extlink(link['href'], escape(link['label']), f' aria-label="{aria}"'))
    return ''.join(links)


def paper_note(paper, lang):
    abstract = paper.get('abstract_html', {}).get(lang)
    note = paper.get('formalization_note', {}).get(lang)
    label = '摘要' if lang == 'zh' else 'Abstract.'
    body = f'<p class="paper-abstract"><strong>{label}</strong> {abstract}</p>' if abstract else ''
    if note:
        body += f'<p class="publication">{escape(note)}</p>'
    return body


def paper_row(paper, index, lang):
    return f'''<li class="paper" id="paper-{index}" value="{index}">
  <span class="paper-number" aria-hidden="true">{index}.</span>
  <div class="paper-body"><h3 class="paper-title">{extlink(paper['title_url'], paper['title_html'])}</h3>
  <p class="authors">{paper['authors_html']}</p><p class="publication">{paper['publication_html'][lang]}</p>{paper_note(paper, lang)}</div>
  <div class="paper-links">{paper_links(paper, lang)}</div>
</li>'''


def home(lang):
    w = WORDS[lang]
    intro = DATA['intro'][lang]
    if lang == 'en':
        first, second = intro.split(' My research', 1)
        biography = f'<p>{escape(first)}</p><p>My research{escape(second)}</p>'
        name = 'Shuhao Zhang <span class="name-secondary" lang="zh-Hans">张书豪</span>'
    else:
        first, second = intro.split('。我的研究', 1)
        biography = f'<p>{escape(first)}。</p><p>我的研究{escape(second)}</p>'
        name = '张书豪 <span class="name-secondary" lang="en">Shuhao Zhang</span>'
    recent = []
    for paper in [p for p in VISIBLE_PAPERS if p['status'] == 'preprint'][:3]:
        publication = f'<p class="publication">{paper["publication_html"][lang]}</p>'
        recent.append(f'''<li><h3 class="paper-title">{extlink(paper['title_url'], paper['title_html'])}</h3><p class="authors">{paper['authors_html']}</p>{publication}{paper_note(paper, lang)}<div class="paper-links">{paper_links(paper, lang)}</div></li>''')
    return f'''<div class="home-content" id="home">
<h1 class="home-heading">{name}</h1>
<p class="contact-line"><a href="mailto:{DATA['email']}">{DATA['email']}</a> · {'中国科学技术大学数学科学学院' if lang == 'zh' else 'School of Mathematical Sciences, USTC'}</p>
<div class="biography">{biography}</div>
<div class="profile-links">{extlink(DATA['arxiv'], w['arxiv'])}{extlink(DATA['orcid'], 'ORCID')}{extlink(DATA['github_profile'], 'GitHub')}<a href="{url_for('research', lang)}#papers">{w['all_papers']}</a><a href="{url_for('talks', lang)}">{w['all_talks']}</a></div>
<section aria-labelledby="recent-heading"><h2 id="recent-heading">{w['recent']}</h2><ul class="latest-papers">{''.join(recent)}</ul></section>
<div class="quick-links"><a href="{url_for('about', lang)}">{w['about_heading']}</a><a href="{url_for('about', lang)}#resources">{w['resources']}</a></div>
</div>'''


def research(lang):
    w = WORDS[lang]
    interests = ''.join(f'<li><strong>{escape(item["title"][lang])}.</strong> {escape(item["description"][lang])}</li>' if lang == 'en' else f'<li><strong>{escape(item["title"][lang])}：</strong>{escape(item["description"][lang])}</li>' for item in DATA['research'])
    rows = {status: [] for status in ['published', 'preprint']}
    for number, paper in enumerate(VISIBLE_PAPERS, 1):
        rows[paper['status']].append(paper_row(paper, number, lang))
    return f'''<h1>{w['research']}</h1>
<section class="research-intro" id="interests" aria-labelledby="interests-heading"><h2 id="interests-heading">{w['interests']}</h2><ul class="interest-list">{interests}</ul></section>
<p>{extlink(DATA['arxiv'], w['arxiv'])} · {extlink(DATA['orcid'], 'ORCID')}</p>
<section id="papers" aria-labelledby="published-heading"><h2 id="published-heading">{w['published']}</h2><ol class="paper-list">{''.join(rows['published'])}</ol>
<h2 id="preprints-heading">{w['preprints']}</h2><ol class="paper-list" start="{len(rows['published']) + 1}">{''.join(rows['preprint'])}</ol></section>'''


def talks(lang):
    rows = []
    for talk in DATA['talks']:
        rows.append(f'''<li class="talk"><time datetime="{talk['date']}">{date_label(talk['date'], lang)}</time><div><h2>{talk['title_html']}</h2><p>{escape(talk['venue'][lang])}</p></div></li>''')
    return f'<h1 id="talks">{WORDS[lang]["talks_heading"]}</h1><ol class="talk-list">{"".join(rows)}</ol>'


def about(lang):
    w = WORDS[lang]
    education = []
    for item in DATA['education']:
        details = ''.join(f'<p>{escape(detail[lang])}</p>' for detail in item['details'])
        education.append(f'''<article class="education-item"><p class="dates">{escape(item['dates'][lang])}</p><h3>{escape(item['institution'][lang])}</h3>{details}</article>''')
    resources = ''.join(f'''<li><h3>{extlink(item['href'], escape(item['title'][lang]))}</h3><p>{escape(item['description'][lang])}</p></li>''' for item in DATA['resources'])
    return f'''<div class="about-content" id="about"><h1>{w['about_heading']}</h1>
<section aria-labelledby="education-heading"><h2 id="education-heading">{w['education']}</h2>{''.join(education)}</section>
<section aria-labelledby="contact-heading"><h2 id="contact-heading">{w['contact']}</h2><address class="address"><p><a href="mailto:{DATA['email']}">{DATA['email']}</a></p><p>{escape(DATA['department'][lang])}</p><p>{escape(DATA['affiliation'][lang])}</p><p>{'中国 · 安徽合肥' if lang == 'zh' else 'Hefei, Anhui, China'}</p></address><p>{extlink(DATA['orcid'], 'ORCID 0009-0006-8212-4489')} · {extlink(DATA['arxiv'], w['arxiv'])}</p></section>
<section id="resources" aria-labelledby="resources-heading"><h2 id="resources-heading">{w['resources']}</h2><ul class="resource-list">{resources}</ul></section></div>'''


def build():
    bodies = {'home': home, 'research': research, 'talks': talks, 'about': about}
    for lang in ['en', 'zh']:
        for page in PAGES:
            target = ROOT / url_for(page, lang).lstrip('/') / 'index.html'
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(document(page, lang, bodies[page](lang)), encoding='utf-8')
    sitemap = '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
    for lang in ['en', 'zh']:
        for page in PAGES:
            sitemap += f'  <url><loc>{absolute(page, lang)}</loc><lastmod>{DATA["updated"]}</lastmod></url>\n'
    # Local article landing pages are maintained separately as static HTML.
    for paper in VISIBLE_PAPERS:
        path = paper['title_url']
        if path.startswith('/') and path.endswith('.html'):
            if not (ROOT / path.lstrip('/')).is_file():
                raise FileNotFoundError(path)
            sitemap += f'  <url><loc>{BASE}{path}</loc><lastmod>{DATA["updated"]}</lastmod></url>\n'
    (ROOT / 'sitemap.xml').write_text(sitemap + '</urlset>\n', encoding='utf-8')
    (ROOT / 'robots.txt').write_text('User-agent: *\nAllow: /\n\nSitemap: ' + BASE + '/sitemap.xml\n', encoding='utf-8')
    error = f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>Page not found | Shuhao Zhang (张书豪)</title><meta name="robots" content="noindex, follow"><link rel="stylesheet" href="/styles.css"><link rel="icon" href="/favicon.svg" type="image/svg+xml"></head><body>{header('error', 'en')}<main id="main" class="page"><h1>Page not found / 未找到页面</h1><p>This page may have moved. You can find papers and contact information through the links below.</p><p lang="zh-Hans">此页面可能已移动，请通过以下链接查阅论文与联系方式。</p><p><a href="/">Home</a> · <a href="/research/">Research</a> · <a href="/talks/">Talks</a> · <a href="/about/">About</a> · <a href="/zh/" lang="zh-Hans">中文首页</a></p></main>{footer('en')}</body></html>
'''
    (ROOT / '404.html').write_text(error, encoding='utf-8')
    print('Built 8 bilingual pages, 404.html, sitemap.xml and robots.txt.')


if __name__ == '__main__':
    build()
